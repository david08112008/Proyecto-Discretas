#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Sistema integrado de rutas aéreas y reservas (Equipo 3).

Compatible con Python 3.7+ y ejecutable como un único archivo:
    python sistema_reservas_vuelos.py
    python sistema_reservas_vuelos.py --test
    python sistema_reservas_vuelos.py --menu

Admite reservas de solo ida e ida y vuelta. Los recorridos de ida y
regreso se calculan independientemente porque el grafo es dirigido.
Cada reserva incluye un único código y un token privado para consultar
y cancelar conjuntamente todos sus trayectos.

Si cryptography está disponible, se usa AES-256-GCM. En su ausencia se
activa un respaldo educativo HMAC-SHA256 (flujo cifrado + MAC).
ATENCIÓN: el respaldo no es AES ni sustituye a una biblioteca criptográfica
bien auditada en producción. Los datos de este ejercicio son simulados.
El historial es volátil: se pierde al cerrar el programa.
"""

# ============================================================================
# BLOQUE 1 — CONFIGURACIÓN, ENTORNO Y ESTRUCTURAS DE DATOS (GANTT 1 A 9)
# T1-T4: teoría de grafos, algoritmos, cifrado y descifrado.
# T5-T7: integración, medidas de seguridad y estructuras de datos.
# T8-T9: entorno Python y arquitectura en un solo archivo portable.
# ============================================================================
import base64
import binascii
import hashlib
import hmac
import heapq
import json
import os
import secrets
import string
import sys
import unicodedata
from collections import deque
from copy import deepcopy
from typing import Any, Callable, Dict, List, Optional, Set, Tuple

try:
    from cryptography.hazmat.primitives.ciphers.aead import AESGCM
    from cryptography.exceptions import InvalidTag
    AES_DISPONIBLE = True
except ImportError:
    AESGCM = None
    InvalidTag = None
    AES_DISPONIBLE = False

CIUDADES_OFICIALES = (
    "Rionegro", "Bogotá", "Pereira", "Cali", "Cartagena", "Barranquilla"
)
CODIGO_ALFABETO = string.ascii_uppercase + string.digits
CRITERIOS = ("barata", "rapida", "menos_escalas")
MODO_AES = "AES-256-GCM"
MODO_RESPALDO = "HMAC-STREAM-SHA256-DEMO"
VERSION_PAQUETE = 1


class ErrorGrafo(ValueError):
    """Señala ciudades, vuelos o itinerarios inválidos."""


class ErrorReserva(ValueError):
    """Señala solicitudes, códigos o autorizaciones inválidas."""


class ErrorSeguridad(ValueError):
    """Impide usar un paquete modificado o una clave incorrecta."""


def _json_canonico(objeto: Any) -> bytes:
    """Representa estructuras como JSON UTF-8 determinista para el AAD."""
    return json.dumps(
        objeto, ensure_ascii=False, sort_keys=True,
        separators=(",", ":")
    ).encode("utf-8")


def _sin_tildes(texto: str) -> str:
    """Compara nombres ignorando tildes, sin alterar el nombre oficial."""
    return "".join(
        caracter for caracter in unicodedata.normalize("NFKD", texto)
        if not unicodedata.combining(caracter)
    ).casefold()


def _texto_obligatorio(valor: Any, campo: str) -> str:
    """Exige un texto sin espacios vacíos en el campo indicado."""
    if not isinstance(valor, str) or not valor.strip():
        raise ErrorReserva("El campo {} no puede estar vacío.".format(campo))
    return valor.strip()


# ============================================================================
# BLOQUE 2 — CONSTRUCCIÓN DEL GRAFO Y REGISTRO DE VUELOS (GANTT 10 A 12)
# T10: construcción del grafo; T11: registro de vuelos;
# T12: origen, destino, costo COP y duración en minutos.
# ============================================================================
class GrafoVuelos:
    """Grafo dirigido: ciudad -> destino -> {precio_cop, duracion_min}."""

    def __init__(self) -> None:
        self.adyacencia: Dict[str, Dict[str, Dict[str, int]]] = {}

    def agregar_ciudad(self, ciudad: str) -> None:
        """Registra una ciudad sin borrar conexiones existentes."""
        if not isinstance(ciudad, str) or not ciudad.strip():
            raise ErrorGrafo("El nombre de la ciudad debe ser válido.")
        nombre = ciudad.strip().title()
        if nombre not in self.adyacencia:
            self.adyacencia[nombre] = {}

    def resolver_ciudad(self, ciudad: str) -> str:
        """Resuelve el nombre oficial, incluso si se omitieron las tildes."""
        if not isinstance(ciudad, str) or not ciudad.strip():
            raise ErrorGrafo("Debe ingresar una ciudad.")
        candidata = ciudad.strip().title()
        if candidata in self.adyacencia:
            return candidata
        for registrada in self.adyacencia:
            if _sin_tildes(registrada) == _sin_tildes(candidata):
                return registrada
        raise ErrorGrafo("Ciudad no registrada: {}.".format(candidata))

    def agregar_vuelo(
        self, origen: str, destino: str, precio_cop: int,
        duracion_min: int
    ) -> None:
        """Agrega una arista dirigida con precio y duración verificables."""
        origen_real = self.resolver_ciudad(origen)
        destino_real = self.resolver_ciudad(destino)
        if origen_real == destino_real:
            raise ErrorGrafo("No se permiten vuelos de una ciudad a sí misma.")
        if type(precio_cop) is not int or precio_cop < 0:
            raise ErrorGrafo("El precio debe ser entero no negativo.")
        if type(duracion_min) is not int or duracion_min < 0:
            raise ErrorGrafo("La duración debe ser entera no negativa.")
        if destino_real in self.adyacencia[origen_real]:
            raise ErrorGrafo("Ya existe ese vuelo dirigido.")
        self.adyacencia[origen_real][destino_real] = {
            "precio_cop": precio_cop,
            "duracion_min": duracion_min,
        }

    def validar_grafo(self) -> None:
        """Comprueba estructura, nodos y pesos de cada conexión."""
        if not self.adyacencia:
            raise ErrorGrafo("El grafo no contiene ciudades.")
        for origen, vuelos in self.adyacencia.items():
            if not isinstance(origen, str) or not origen.strip():
                raise ErrorGrafo("Existe una ciudad inválida.")
            if not isinstance(vuelos, dict):
                raise ErrorGrafo("La lista de vuelos no es un diccionario.")
            for destino, detalles in vuelos.items():
                if destino not in self.adyacencia:
                    raise ErrorGrafo("Un vuelo apunta a una ciudad inexistente.")
                if destino == origen:
                    raise ErrorGrafo("Se encontró un vuelo hacia sí mismo.")
                if not isinstance(detalles, dict) or set(detalles) != {
                    "precio_cop", "duracion_min"
                }:
                    raise ErrorGrafo("Los detalles de un vuelo están incompletos.")
                if any(type(valor) is not int or valor < 0
                       for valor in detalles.values()):
                    raise ErrorGrafo("Los pesos deben ser enteros no negativos.")

    def numero_vuelos(self) -> int:
        """Cuenta las aristas del grafo dirigido."""
        return sum(len(vuelos) for vuelos in self.adyacencia.values())

    def mostrar_grafo(self) -> str:
        """Devuelve una representación textual de ciudades y vuelos."""
        self.validar_grafo()
        lineas = ["RED DE VUELOS (valores académicos simulados)"]
        for ciudad, destinos in self.adyacencia.items():
            lineas.append("{}:".format(ciudad))
            if not destinos:
                lineas.append("  Sin vuelos de salida")
            for destino, datos in destinos.items():
                lineas.append(
                    "  -> {} | {:,} COP | {} min".format(
                        destino, datos["precio_cop"], datos["duracion_min"]
                    )
                )
        lineas.append(
            "Total: {} ciudades, {} vuelos dirigidos.".format(
                len(self.adyacencia), self.numero_vuelos()
            )
        )
        return "\n".join(lineas)

    def datos_itinerario(self, ruta: List[str], criterio: str) -> Dict[str, Any]:
        """Calcula valores totales de una ruta sobre las aristas reales."""
        if not isinstance(ruta, list) or not ruta:
            raise ErrorGrafo("La ruta debe contener al menos una ciudad.")
        precio = 0
        minutos = 0
        for indice in range(len(ruta) - 1):
            origen = ruta[indice]
            destino = ruta[indice + 1]
            try:
                detalle = self.adyacencia[origen][destino]
            except KeyError:
                raise ErrorGrafo("La ruta incluye un vuelo inexistente.")
            precio += detalle["precio_cop"]
            minutos += detalle["duracion_min"]
        tramos = max(0, len(ruta) - 1)
        return {
            "criterio": criterio,
            "itinerario": list(ruta),
            "costo_cop": precio,
            "duracion_min": minutos,
            "tramos": tramos,
            "escalas": max(0, tramos - 1),
        }


def cargar_red_oficial() -> GrafoVuelos:
    """Carga exactamente las 6 ciudades y 13 aristas de las Tareas 24-27."""
    grafo = GrafoVuelos()
    for ciudad in CIUDADES_OFICIALES:
        grafo.agregar_ciudad(ciudad)
    vuelos: List[Tuple[str, str, int, int]] = [
        ("Rionegro", "Bogotá", 350000, 55),
        ("Rionegro", "Pereira", 120000, 45),
        ("Rionegro", "Cali", 260000, 65),
        ("Pereira", "Bogotá", 150000, 70),
        ("Pereira", "Cali", 60000, 50),
        ("Cali", "Bogotá", 60000, 85),
        ("Cali", "Cartagena", 180000, 100),
        ("Bogotá", "Rionegro", 210000, 65),
        ("Bogotá", "Cartagena", 300000, 95),
        ("Bogotá", "Barranquilla", 250000, 110),
        ("Cartagena", "Barranquilla", 70000, 45),
        ("Barranquilla", "Cartagena", 90000, 55),
        ("Barranquilla", "Rionegro", 400000, 100),
    ]
    for origen, destino, precio, duracion in vuelos:
        grafo.agregar_vuelo(origen, destino, precio, duracion)
    grafo.validar_grafo()
    return grafo


# ============================================================================
# BLOQUE 3 — ALGORITMOS DE BÚSQUEDA DE RUTAS (GANTT 13 A 16)
# T13: Dijkstra por precio; T14: Dijkstra por tiempo;
# T15-T16: mínimo de conexiones/escala mediante BFS; DFS de alternativas.
# ============================================================================
def _verificar_extremos(grafo: GrafoVuelos, origen: str, destino: str
                       ) -> Tuple[str, str]:
    """Comprueba origen y destino antes de explorar el grafo."""
    primero = grafo.resolver_ciudad(origen)
    ultimo = grafo.resolver_ciudad(destino)
    if primero == ultimo:
        raise ErrorGrafo("El origen y destino deben ser diferentes.")
    return primero, ultimo


def _dijkstra(grafo: GrafoVuelos, origen: str, destino: str,
              campo: str) -> List[str]:
    """Encuentra el camino de peso acumulado mínimo usando heapq."""
    inicio, fin = _verificar_extremos(grafo, origen, destino)
    mejores: Dict[str, int] = {inicio: 0}
    cola: List[Tuple[int, str, List[str]]] = [(0, inicio, [inicio])]
    while cola:
        costo, actual, camino = heapq.heappop(cola)
        if costo != mejores[actual]:
            continue
        if actual == fin:
            return camino
        for vecino, datos in grafo.adyacencia[actual].items():
            nuevo = costo + datos[campo]
            if vecino not in mejores or nuevo < mejores[vecino]:
                mejores[vecino] = nuevo
                heapq.heappush(cola, (nuevo, vecino, camino + [vecino]))
    raise ErrorGrafo("No existe ruta de {} a {}.".format(inicio, fin))


def ruta_mas_barata(grafo: GrafoVuelos, origen: str,
                    destino: str) -> Dict[str, Any]:
    """Tarea 13: selecciona la ruta de menor costo total en COP."""
    ruta = _dijkstra(grafo, origen, destino, "precio_cop")
    return grafo.datos_itinerario(ruta, "barata")


def ruta_mas_rapida(grafo: GrafoVuelos, origen: str,
                    destino: str) -> Dict[str, Any]:
    """Tarea 14: selecciona la ruta de menor duración total en minutos."""
    ruta = _dijkstra(grafo, origen, destino, "duracion_min")
    return grafo.datos_itinerario(ruta, "rapida")


def ruta_menos_escalas(grafo: GrafoVuelos, origen: str,
                       destino: str) -> Dict[str, Any]:
    """Tareas 15-16: BFS minimiza tramos sin leer tarifas ni duraciones."""
    inicio, fin = _verificar_extremos(grafo, origen, destino)
    pendientes = deque([(inicio, [inicio])])
    visitados: Set[str] = {inicio}
    while pendientes:
        ciudad, ruta = pendientes.popleft()
        if ciudad == fin:
            return grafo.datos_itinerario(ruta, "menos_escalas")
        for vecino in grafo.adyacencia[ciudad]:
            if vecino not in visitados:
                visitados.add(vecino)
                pendientes.append((vecino, ruta + [vecino]))
    raise ErrorGrafo("No existe ruta de {} a {}.".format(inicio, fin))


def buscar_todos_los_caminos(grafo: GrafoVuelos, origen: str,
                             destino: str) -> List[Dict[str, Any]]:
    """Enumera con DFS todos los caminos simples entre las dos ciudades."""
    inicio, fin = _verificar_extremos(grafo, origen, destino)
    opciones: List[Dict[str, Any]] = []

    def explorar(ciudad: str, camino: List[str]) -> None:
        """Avanza sin repetir ciudades y evita ciclos."""
        if ciudad == fin:
            opciones.append(grafo.datos_itinerario(camino, "alternativa"))
            return
        for vecino in grafo.adyacencia[ciudad]:
            if vecino not in camino:
                explorar(vecino, camino + [vecino])

    explorar(inicio, [inicio])
    opciones.sort(key=lambda item: (
        item["costo_cop"], item["tramos"], item["itinerario"]
    ))
    return opciones


def buscar_ruta(grafo: GrafoVuelos, origen: str, destino: str,
                criterio: str) -> Dict[str, Any]:
    """Selecciona el algoritmo según el criterio solicitado."""
    criterio_final = _texto_obligatorio(criterio, "criterio").lower()
    funciones: Dict[str, Callable[[GrafoVuelos, str, str], Dict[str, Any]]] = {
        "barata": ruta_mas_barata,
        "rapida": ruta_mas_rapida,
        "menos_escalas": ruta_menos_escalas,
    }
    if criterio_final not in funciones:
        raise ErrorReserva("Criterio no permitido; use barata, rapida o menos_escalas.")
    return funciones[criterio_final](grafo, origen, destino)


def buscar_viaje(grafo: GrafoVuelos, origen: str, destino: str,
                 criterio: str, tipo_viaje: str = "solo_ida"
                 ) -> Dict[str, Any]:
    """Busca ida y, opcionalmente, regreso, sin invertir artificialmente rutas.

    Calcula cada recorrido por separado con el mismo criterio. Devuelve los
    datos de cada trayecto y los totales combinados. Las escalas totales son
    la suma de las escalas de cada trayecto, no tramos_totales menos uno.
    """
    tipo = _texto_obligatorio(tipo_viaje, "tipo de viaje").lower()
    if tipo not in ("solo_ida", "ida_vuelta"):
        raise ErrorReserva("Tipo de viaje no permitido: solo_ida o ida_vuelta.")
    ida = buscar_ruta(grafo, origen, destino, criterio)
    # Es imprescindible que el regreso exista ANTES de crear la reserva.
    regreso = (buscar_ruta(grafo, destino, origen, criterio)
               if tipo == "ida_vuelta" else None)
    return {
        "tipo_viaje": tipo,
        "ida": ida,
        "regreso": regreso,
        "costo_cop": ida["costo_cop"] + (regreso["costo_cop"] if regreso else 0),
        "duracion_min": (ida["duracion_min"] +
                         (regreso["duracion_min"] if regreso else 0)),
        "tramos": ida["tramos"] + (regreso["tramos"] if regreso else 0),
        "escalas": ida["escalas"] + (regreso["escalas"] if regreso else 0),
    }


# ============================================================================
# BLOQUE 4 — RESERVAS Y CIFRADO/DESCIFRADO (GANTT 17 A 19)
# T17: registrar reservas y consultar por código único de 6 caracteres.
# T18: cifrar datos personales. T19: descifrarlos y autenticar.
# ============================================================================
class ServicioCifradoAES:
    """AES-256-GCM opcional o respaldo educativo estándar sin dependencias.

    El respaldo usa HMAC como PRF para producir un flujo XOR y aplica
    HMAC-SHA256 al mensaje cifrado antes de descifrar (Encrypt-then-MAC).
    No es AES ni un esquema revisado para uso en producción.
    """

    def __init__(self, clave: Optional[bytes] = None,
                 forzar_respaldo: bool = False) -> None:
        if clave is None:
            clave = secrets.token_bytes(32)
        if not isinstance(clave, bytes) or len(clave) != 32:
            raise ErrorSeguridad("La clave maestra debe contener 32 bytes.")
        self._clave = clave
        self.modo = MODO_AES if AES_DISPONIBLE and not forzar_respaldo else MODO_RESPALDO
        self._nonces_usados: Set[bytes] = set()

    def _llaves_respaldo(self) -> Tuple[bytes, bytes]:
        """Deriva llaves diferentes para cifrado y autenticación."""
        enc = hmac.new(self._clave, b"RESERVAS|ENC|V1", hashlib.sha256).digest()
        mac = hmac.new(self._clave, b"RESERVAS|MAC|V1", hashlib.sha256).digest()
        return enc, mac

    @staticmethod
    def _flujo_hmac(llave: bytes, nonce: bytes, longitud: int) -> bytes:
        """Genera bloques pseudoaleatorios con contador de 64 bits."""
        bloques = []
        indice = 0
        restantes = longitud
        while restantes > 0:
            bloque = hmac.new(
                llave, b"RESERVAS|FLUJO|V1" + nonce + indice.to_bytes(8, "big"),
                hashlib.sha256
            ).digest()
            bloques.append(bloque[:restantes])
            restantes -= min(len(bloque), restantes)
            indice += 1
        return b"".join(bloques)

    @staticmethod
    def _xor(datos: bytes, mascara: bytes) -> bytes:
        """Combina bytes en modo flujo; solo se usa tras validar el MAC."""
        return bytes(a ^ b for a, b in zip(datos, mascara))

    def _aad(self, metadatos: Dict[str, Any]) -> bytes:
        """Incluye versión y modo en el contexto autenticado canónico."""
        return _json_canonico({
            "dominio": "RESERVAS-EQUIPO3-V1",
            "version": VERSION_PAQUETE,
            "algoritmo": self.modo,
            "metadatos": metadatos,
        })

    def cifrar(self, pasajero: Dict[str, str],
              metadatos: Dict[str, Any]) -> Dict[str, Any]:
        """Cifra nombre, documento y teléfono y autentica los metadatos."""
        if not isinstance(pasajero, dict) or set(pasajero) != {
            "nombre", "documento", "telefono"
        }:
            raise ErrorReserva("Datos del pasajero incompletos.")
        for clave, valor in pasajero.items():
            _texto_obligatorio(valor, clave)
        if not isinstance(metadatos, dict):
            raise ErrorSeguridad("Los metadatos de la reserva son inválidos.")
        contenido = _json_canonico(pasajero)
        # Registrar nonces para impedir reutilización accidental durante la sesión.
        nonce = os.urandom(12)
        for _ in range(20):
            if nonce not in self._nonces_usados:
                break
            nonce = os.urandom(12)
        if nonce in self._nonces_usados:
            raise ErrorSeguridad("No se pudo generar un nonce único.")
        aad = self._aad(metadatos)
        if self.modo == MODO_AES:
            resultado = AESGCM(self._clave).encrypt(nonce, contenido, aad)
        else:
            llave_enc, llave_mac = self._llaves_respaldo()
            mascara = self._flujo_hmac(llave_enc, nonce, len(contenido))
            cifrado = self._xor(contenido, mascara)
            mac_input = (
                b"RESERVAS|ETM|V1" + len(aad).to_bytes(8, "big") +
                aad + nonce + cifrado
            )
            etiqueta = hmac.new(llave_mac, mac_input, hashlib.sha256).digest()
            resultado = cifrado + etiqueta
        self._nonces_usados.add(nonce)
        return {
            "version": VERSION_PAQUETE,
            "algoritmo": self.modo,
            "nonce": base64.b64encode(nonce).decode("ascii"),
            "ciphertext": base64.b64encode(resultado).decode("ascii"),
        }

    def descifrar(self, paquete: Dict[str, Any],
                 metadatos: Dict[str, Any]) -> Dict[str, str]:
        """Valida formato y autenticidad antes de devolver datos personales."""
        if not isinstance(paquete, dict) or set(paquete) != {
            "version", "algoritmo", "nonce", "ciphertext"
        }:
            raise ErrorSeguridad("El paquete cifrado está incompleto.")
        if paquete["version"] != VERSION_PAQUETE or paquete["algoritmo"] != self.modo:
            raise ErrorSeguridad("Versión o algoritmo de cifrado incompatibles.")
        if not isinstance(paquete["nonce"], str) or not isinstance(
            paquete["ciphertext"], str
        ):
            raise ErrorSeguridad("Formato Base64 inválido.")
        try:
            nonce = base64.b64decode(paquete["nonce"], validate=True)
            resultado = base64.b64decode(paquete["ciphertext"], validate=True)
        except (ValueError, binascii.Error):
            raise ErrorSeguridad("El paquete contiene Base64 inválido.")
        if len(nonce) != 12 or len(resultado) < (16 if self.modo == MODO_AES else 32):
            raise ErrorSeguridad("El nonce o la etiqueta tienen longitud incorrecta.")
        aad = self._aad(metadatos)
        if self.modo == MODO_AES:
            try:
                contenido = AESGCM(self._clave).decrypt(nonce, resultado, aad)
            except InvalidTag:
                raise ErrorSeguridad("Autenticación fallida: paquete o clave alterados.")
        else:
            llave_enc, llave_mac = self._llaves_respaldo()
            cifrado, etiqueta = resultado[:-32], resultado[-32:]
            mac_input = (
                b"RESERVAS|ETM|V1" + len(aad).to_bytes(8, "big") +
                aad + nonce + cifrado
            )
            esperada = hmac.new(llave_mac, mac_input, hashlib.sha256).digest()
            if not hmac.compare_digest(etiqueta, esperada):
                raise ErrorSeguridad("Autenticación fallida: paquete o clave alterados.")
            mascara = self._flujo_hmac(llave_enc, nonce, len(cifrado))
            contenido = self._xor(cifrado, mascara)
        try:
            pasajero = json.loads(contenido.decode("utf-8"))
        except (UnicodeError, ValueError):
            raise ErrorSeguridad("Los datos autenticados tienen JSON inválido.")
        if not isinstance(pasajero, dict) or set(pasajero) != {
            "nombre", "documento", "telefono"
        }:
            raise ErrorSeguridad("El paquete recuperado tiene estructura incorrecta.")
        for campo, valor in pasajero.items():
            if not isinstance(valor, str) or not valor.strip():
                raise ErrorSeguridad("Se recuperó un campo personal inválido.")
        return pasajero


class GestorReservas:
    """Registra, consulta y cancela reservas cifradas en un diccionario O(1)."""

    METADATOS = (
        "codigo_reserva", "origen", "destino", "criterio", "itinerario",
        "costo_cop", "duracion_min", "tramos", "escalas", "estado"
    )
    CAMPOS_IDA_VUELTA = (
        "itinerario_regreso", "costo_ida_cop", "costo_regreso_cop",
        "duracion_ida_min", "duracion_regreso_min", "escalas_ida",
        "escalas_regreso", "tramos_ida", "tramos_regreso"
    )

    def __init__(self, grafo: GrafoVuelos,
                 cifrado: Optional[ServicioCifradoAES] = None) -> None:
        grafo.validar_grafo()
        self.grafo = grafo
        self.cifrado = cifrado if cifrado is not None else ServicioCifradoAES()
        self.base_datos_reservas: Dict[str, Dict[str, Any]] = {}

    def generar_codigo_reserva(self) -> str:
        """Obtiene con secrets seis caracteres alfanuméricos únicos."""
        for _ in range(1000):
            codigo = "".join(secrets.choice(CODIGO_ALFABETO) for _ in range(6))
            if codigo not in self.base_datos_reservas:
                return codigo
        raise ErrorReserva("No fue posible generar otro código de reserva.")

    def _verificador(self, codigo: str, token: str) -> bytes:
        """Crea un verificador HMAC sin guardar el token de consulta."""
        return hmac.new(
            self.cifrado._clave,
            b"RESERVAS|ACCESO|V1|" + codigo.encode("ascii") + b"|" +
            token.encode("utf-8"), hashlib.sha256
        ).digest()

    @classmethod
    def _metadatos(cls, registro: Dict[str, Any]) -> Dict[str, Any]:
        """Extrae metadatos autenticados conservando el AAD de reservas antiguas.

        Las reservas previas (sin tipo_viaje) mantienen su formato original.
        Las nuevas autentican tipo_viaje y, si corresponde, ambos tramos.
        """
        try:
            campos = {campo: deepcopy(registro[campo]) for campo in cls.METADATOS}
            if "tipo_viaje" in registro:
                tipo = registro["tipo_viaje"]
                if tipo not in ("solo_ida", "ida_vuelta"):
                    raise ErrorSeguridad("Tipo de viaje alterado.")
                campos["tipo_viaje"] = tipo
                if tipo == "ida_vuelta":
                    for campo in cls.CAMPOS_IDA_VUELTA:
                        campos[campo] = deepcopy(registro[campo])
                elif any(campo in registro for campo in cls.CAMPOS_IDA_VUELTA):
                    raise ErrorSeguridad("Datos de regreso inesperados.")
            return campos
        except KeyError as error:
            raise ErrorSeguridad("Falta un campo autenticado en la reserva.") from error

    def crear_reserva(
        self, origen: str, destino: str, criterio: str,
        nombre: str, documento: str, telefono: str,
        tipo_viaje: str = "solo_ida"
    ) -> Tuple[str, str]:
        """Reserva uno o dos trayectos bajo un único código y token privado.

        Valida ambos sentidos del grafo ANTES de cifrar o insertar, por lo
        que un regreso imposible no deja una reserva de ida incompleta.
        El token no se guarda en claro y se entrega una sola vez.
        """
        nombre_final = _texto_obligatorio(nombre, "nombre")
        documento_final = _texto_obligatorio(documento, "documento")
        telefono_final = _texto_obligatorio(telefono, "teléfono")
        viaje = buscar_viaje(self.grafo, origen, destino, criterio, tipo_viaje)
        ida = viaje["ida"]
        regreso = viaje["regreso"]
        codigo = self.generar_codigo_reserva()
        token = secrets.token_urlsafe(18)
        registro: Dict[str, Any] = {
            "codigo_reserva": codigo,
            "origen": ida["itinerario"][0],
            "destino": ida["itinerario"][-1],
            "criterio": ida["criterio"],
            "tipo_viaje": viaje["tipo_viaje"],
            "itinerario": list(ida["itinerario"]),
            "costo_cop": viaje["costo_cop"],
            "duracion_min": viaje["duracion_min"],
            "tramos": viaje["tramos"],
            "escalas": viaje["escalas"],
            "estado": "CONFIRMADA",
        }
        if regreso is not None:
            registro.update({
                "itinerario_regreso": list(regreso["itinerario"]),
                "costo_ida_cop": ida["costo_cop"],
                "costo_regreso_cop": regreso["costo_cop"],
                "duracion_ida_min": ida["duracion_min"],
                "duracion_regreso_min": regreso["duracion_min"],
                "escalas_ida": ida["escalas"],
                "escalas_regreso": regreso["escalas"],
                "tramos_ida": ida["tramos"],
                "tramos_regreso": regreso["tramos"],
            })
        # Los metadatos de los DOS vuelos quedan protegidos como AAD.
        paquete = self.cifrado.cifrar({
            "nombre": nombre_final,
            "documento": documento_final,
            "telefono": telefono_final,
        }, self._metadatos(registro))
        registro["datos_pasajero_cifrados"] = paquete
        registro["verificador_acceso"] = self._verificador(codigo, token)
        if codigo in self.base_datos_reservas:
            raise ErrorReserva("Se detectó un código duplicado.")
        self.base_datos_reservas[codigo] = registro
        return codigo, token

    def _autorizado(self, codigo: str, token: str) -> Dict[str, Any]:
        """Exige código válido y token independiente para acceder al registro."""
        codigo = _texto_obligatorio(codigo, "código").upper()
        if len(codigo) != 6 or any(c not in CODIGO_ALFABETO for c in codigo):
            raise ErrorReserva("El código debe tener seis caracteres alfanuméricos.")
        token = _texto_obligatorio(token, "token privado")
        registro = self.base_datos_reservas.get(codigo)
        if registro is None:
            raise ErrorReserva("No existe una reserva con ese código.")
        verificador = self._verificador(codigo, token)
        if not hmac.compare_digest(verificador, registro["verificador_acceso"]):
            raise ErrorReserva("Autorización denegada: token de consulta incorrecto.")
        return registro

    def buscar_reserva(self, codigo: str, token: str) -> Dict[str, Any]:
        """Consulta por índice y descifra solo tras autorizar la lectura."""
        registro = self._autorizado(codigo, token)
        datos = self.cifrado.descifrar(
            registro["datos_pasajero_cifrados"], self._metadatos(registro)
        )
        resultado = self._metadatos(registro)
        resultado["datos_pasajero"] = datos
        return resultado

    def cancelar_reserva(self, codigo: str, token: str) -> bool:
        """Cancela sin romper AAD: cifra de nuevo con nonce nuevo y estado nuevo."""
        registro = self._autorizado(codigo, token)
        if registro["estado"] == "CANCELADA":
            return False
        # Primero se comprueba la integridad del estado anterior.
        datos = self.cifrado.descifrar(
            registro["datos_pasajero_cifrados"], self._metadatos(registro)
        )
        nuevos_metadatos = self._metadatos(registro)
        nuevos_metadatos["estado"] = "CANCELADA"
        paquete_nuevo = self.cifrado.cifrar(datos, nuevos_metadatos)
        # Actualización atómica en memoria tras validar/cifrar correctamente.
        actualizado = dict(nuevos_metadatos)
        actualizado["datos_pasajero_cifrados"] = paquete_nuevo
        actualizado["verificador_acceso"] = registro["verificador_acceso"]
        self.base_datos_reservas[registro["codigo_reserva"]] = actualizado
        return True


# ============================================================================
# BLOQUE 5 — INTEGRACIÓN Y PRUEBAS (GANTT 20 Y 22 A 31)
# T20: integración; T22: comprobar grafo; T23: tarifa; T24: tiempo;
# T25: escalas; T26: registros; T27-T28: cifrado/descifrado;
# T29: errores; T30: correcciones; T31: verificación final.
# (La interfaz, tarea 21 del Gantt, se define en el bloque 6 solicitado.)
# ============================================================================
def _afirmar(condicion: bool, descripcion: str) -> None:
    """Verifica una condición sin depender del indicador -O de Python."""
    if not condicion:
        raise AssertionError(descripcion)


def _debe_fallar(accion: Callable[[], Any], error_esperado: Any,
                 descripcion: str) -> None:
    """Comprueba que una entrada incorrecta se rechace con la excepción prevista."""
    try:
        accion()
    except error_esperado:
        return
    raise AssertionError("No se rechazó el caso: {}".format(descripcion))


def _alterar_un_byte(base64_texto: str) -> str:
    """Altera un bit manteniendo Base64 y longitud correctos."""
    bytes_modificados = bytearray(base64.b64decode(base64_texto, validate=True))
    bytes_modificados[0] ^= 1
    return base64.b64encode(bytes_modificados).decode("ascii")


def _probar_busquedas(grafo: GrafoVuelos) -> int:
    """Audita resultados con enumeración independiente de caminos simples."""
    pruebas: List[Tuple[str, str, str, List[str], int]] = [
        ("Rionegro", "Bogotá", "barata",
         ["Rionegro", "Pereira", "Cali", "Bogotá"], 240000),
        ("Bogotá", "Rionegro", "barata", ["Bogotá", "Rionegro"], 210000),
        ("Rionegro", "Cartagena", "rapida",
         ["Rionegro", "Bogotá", "Cartagena"], 150),
        ("Bogotá", "Barranquilla", "rapida",
         ["Bogotá", "Barranquilla"], 110),
        ("Pereira", "Barranquilla", "menos_escalas",
         ["Pereira", "Bogotá", "Barranquilla"], 2),
        ("Cali", "Pereira", "menos_escalas",
         ["Cali", "Bogotá", "Rionegro", "Pereira"], 3),
    ]
    for origen, destino, criterio, esperada, valor in pruebas:
        resultado = buscar_ruta(grafo, origen, destino, criterio)
        alternativas = buscar_todos_los_caminos(grafo, origen, destino)
        campo = {"barata": "costo_cop", "rapida": "duracion_min",
                 "menos_escalas": "tramos"}[criterio]
        minimo = min(opcion[campo] for opcion in alternativas)
        _afirmar(resultado["itinerario"] == esperada, "Ruta no esperada: " + criterio)
        _afirmar(resultado[campo] == valor == minimo,
                 "El algoritmo no calculó el mínimo: " + criterio)
        _afirmar(resultado["escalas"] == max(0, resultado["tramos"] - 1),
                 "Cálculo de escalas erróneo.")
    return len(pruebas)


def _probar_motor(grafo: GrafoVuelos, motor: ServicioCifradoAES) -> Dict[str, int]:
    """Crea y verifica reservas; audita rechazos y cancelación."""
    gestor = GestorReservas(grafo, motor)
    casos: List[Tuple[str, str, str, int, int, int]] = [
        ("Rionegro", "Bogotá", "barata", 240000, 180, 2),
        ("Rionegro", "Cartagena", "rapida", 650000, 150, 1),
        ("Pereira", "Barranquilla", "menos_escalas", 400000, 180, 1),
        ("Bogotá", "Rionegro", "rapida", 210000, 65, 0),
        ("Cali", "Pereira", "menos_escalas", 390000, 195, 2),
        ("Bogotá", "Barranquilla", "barata", 250000, 110, 0),
    ]
    accesos: List[Tuple[str, str]] = []
    nonces: Set[str] = set()
    for numero, caso in enumerate(casos, 1):
        origen, destino, criterio, precio, tiempo, escalas = caso
        nombre = "Pasajero de prueba {}".format(numero)
        documento = "DOC{:03d}".format(numero)
        codigo, token = gestor.crear_reserva(
            origen, destino, criterio, nombre, documento, "3000000000"
        )
        _afirmar(len(codigo) == 6 and codigo.isalnum(), "Código inválido.")
        _afirmar(codigo not in [anterior for anterior, _ in accesos],
                 "Código repetido.")
        reserva = gestor.buscar_reserva(codigo, token)
        _afirmar(reserva["costo_cop"] == precio, "Tarifa incorrecta.")
        _afirmar(reserva["duracion_min"] == tiempo, "Duración incorrecta.")
        _afirmar(reserva["escalas"] == escalas, "Escalas incorrectas.")
        _afirmar(reserva["datos_pasajero"] == {
            "nombre": nombre, "documento": documento, "telefono": "3000000000"
        }, "Los datos descifrados no coinciden.")
        almacenada = gestor.base_datos_reservas[codigo]
        _afirmar("datos_pasajero" not in almacenada, "Datos personales sin cifrar.")
        _afirmar(nombre not in repr(almacenada), "Texto personal visible.")
        nonce = almacenada["datos_pasajero_cifrados"]["nonce"]
        _afirmar(nonce not in nonces, "Nonce repetido.")
        nonces.add(nonce)
        accesos.append((codigo, token))

    # Tarea 27: los datos se recuperan exclusivamente con el token.
    codigo, token = accesos[0]
    _debe_fallar(lambda: gestor.buscar_reserva(codigo, "incorrecto"),
                 ErrorReserva, "acceso no autorizado")
    _debe_fallar(lambda: gestor.buscar_reserva("AAAAAA", token),
                 ErrorReserva, "reserva inexistente")

    # Tareas 28-29: manipular ciphertext, nonce, AAD y clave.
    paquete_original = deepcopy(
        gestor.base_datos_reservas[codigo]["datos_pasajero_cifrados"]
    )
    registro = gestor.base_datos_reservas[codigo]
    metadatos = GestorReservas._metadatos(registro)
    for campo in ("ciphertext", "nonce"):
        corrupto = deepcopy(paquete_original)
        corrupto[campo] = _alterar_un_byte(corrupto[campo])
        _debe_fallar(lambda p=corrupto: motor.descifrar(p, metadatos),
                     ErrorSeguridad, campo + " alterado")
    aad_alterado = deepcopy(metadatos)
    aad_alterado["costo_cop"] += 1
    _debe_fallar(lambda: motor.descifrar(paquete_original, aad_alterado),
                 ErrorSeguridad, "AAD alterado")
    otro_motor = ServicioCifradoAES(
        secrets.token_bytes(32), forzar_respaldo=(motor.modo == MODO_RESPALDO)
    )
    _debe_fallar(lambda: otro_motor.descifrar(paquete_original, metadatos),
                 ErrorSeguridad, "clave incorrecta")
    incompleto = deepcopy(paquete_original)
    del incompleto["nonce"]
    _debe_fallar(lambda: motor.descifrar(incompleto, metadatos),
                 ErrorSeguridad, "paquete incompleto")

    # Tarea 29: cancelar implica actualizar AAD y volver a cifrar.
    previo = gestor.base_datos_reservas[codigo]["datos_pasajero_cifrados"]["nonce"]
    _afirmar(gestor.cancelar_reserva(codigo, token), "No se pudo cancelar.")
    posterior = gestor.base_datos_reservas[codigo]["datos_pasajero_cifrados"]["nonce"]
    _afirmar(previo != posterior, "No se renovó el nonce al cancelar.")
    _afirmar(gestor.buscar_reserva(codigo, token)["estado"] == "CANCELADA",
             "La cancelación no conserva un paquete íntegro.")
    _afirmar(not gestor.cancelar_reserva(codigo, token),
             "La segunda cancelación debe indicar que ya estaba cancelada.")

    # Tarea 30: errores controlados y ausencia de rutas.
    _debe_fallar(
        lambda: gestor.crear_reserva("Rionegro", "Bogotá", "barata",
                                    "  ", "DOC999", "3000000000"),
        ErrorReserva, "nombre vacío"
    )
    _debe_fallar(
        lambda: gestor.crear_reserva("Medellín", "Bogotá", "barata",
                                    "Prueba", "DOC999", "3000000000"),
        ErrorGrafo, "ciudad inexistente"
    )
    _debe_fallar(
        lambda: gestor.crear_reserva("Rionegro", "Bogotá", "aleatoria",
                                    "Prueba", "DOC999", "3000000000"),
        ErrorReserva, "criterio inválido"
    )
    _debe_fallar(
        lambda: gestor.crear_reserva("Rionegro", "Rionegro", "barata",
                                    "Prueba", "DOC999", "3000000000"),
        ErrorGrafo, "origen igual a destino"
    )
    desconectado = cargar_red_oficial()
    desconectado.agregar_ciudad("Leticia")
    _debe_fallar(lambda: ruta_mas_barata(desconectado, "Leticia", "Bogotá"),
                 ErrorGrafo, "ruta imposible")
    _debe_fallar(lambda: grafo.agregar_vuelo("Rionegro", "Leticia", 100, -1),
                 ErrorGrafo, "destino inexistente")
    _afirmar(len(gestor.base_datos_reservas) == 6,
             "Las pruebas negativas modificaron el historial.")
    return {"reservas": len(accesos), "nonces": len(nonces), "rechazos": 13,
            "cancelaciones": 1}


def _probar_ida_y_vuelta(grafo: GrafoVuelos,
                         cifrado: ServicioCifradoAES) -> Dict[str, int]:
    """Comprueba reservas de dos trayectos, AAD, tokens y cancelación global."""
    gestor = GestorReservas(grafo, cifrado)
    casos: List[Tuple[str, str, str, List[str], List[str], int, int, int]] = [
        ("Rionegro", "Bogotá", "barata",
         ["Rionegro", "Pereira", "Cali", "Bogotá"],
         ["Bogotá", "Rionegro"], 450000, 245, 2),
        ("Rionegro", "Cartagena", "rapida",
         ["Rionegro", "Bogotá", "Cartagena"],
         ["Cartagena", "Barranquilla", "Rionegro"], 1120000, 295, 2),
        ("Pereira", "Barranquilla", "menos_escalas",
         ["Pereira", "Bogotá", "Barranquilla"],
         ["Barranquilla", "Rionegro", "Pereira"], 920000, 325, 2),
        ("Bogotá", "Rionegro", "barata",
         ["Bogotá", "Rionegro"],
         ["Rionegro", "Pereira", "Cali", "Bogotá"], 450000, 245, 2),
        ("Cali", "Pereira", "menos_escalas",
         ["Cali", "Bogotá", "Rionegro", "Pereira"],
         ["Pereira", "Cali"], 450000, 245, 2),
    ]
    codigos: Set[str] = set()
    nonces: Set[str] = set()
    accesos: List[Tuple[str, str]] = []
    for indice, caso in enumerate(casos, 1):
        origen, destino, criterio, ruta_ida, ruta_regreso, precio, minutos, escalas = caso
        viaje = buscar_viaje(grafo, origen, destino, criterio, "ida_vuelta")
        _afirmar(viaje["ida"]["itinerario"] == ruta_ida,
                 "Itinerario de ida inesperado.")
        _afirmar(viaje["regreso"]["itinerario"] == ruta_regreso,
                 "Itinerario de regreso inesperado.")
        _afirmar((viaje["costo_cop"], viaje["duracion_min"],
                  viaje["escalas"]) == (precio, minutos, escalas),
                 "Totales ida y vuelta incorrectos.")
        # Verificación independiente con DFS, en ambas direcciones.
        campo = {"barata": "costo_cop", "rapida": "duracion_min",
                 "menos_escalas": "tramos"}[criterio]
        for salida, llegada, recorrido in (
            (origen, destino, viaje["ida"]),
            (destino, origen, viaje["regreso"])
        ):
            alternativos = buscar_todos_los_caminos(grafo, salida, llegada)
            _afirmar(recorrido[campo] == min(opcion[campo] for opcion in alternativos),
                     "Un trayecto no es óptimo en {}.".format(criterio))
        nombre = "Pasajero ida y vuelta {}".format(indice)
        codigo, token = gestor.crear_reserva(
            origen, destino, criterio, nombre, "RT{:03d}".format(indice),
            "3000000000", "ida_vuelta"
        )
        _afirmar(len(codigo) == 6 and codigo.isalnum() and codigo not in codigos,
                 "Código de reserva inválido o repetido.")
        codigos.add(codigo)
        acceso = gestor.buscar_reserva(codigo, token)
        _afirmar(acceso["estado"] == "CONFIRMADA" and
                 acceso["tipo_viaje"] == "ida_vuelta", "Estado o tipo incorrecto.")
        _afirmar(acceso["itinerario"] == ruta_ida and
                 acceso["itinerario_regreso"] == ruta_regreso,
                 "No se almacenaron los dos itinerarios.")
        _afirmar((acceso["costo_cop"], acceso["duracion_min"],
                  acceso["escalas"]) == (precio, minutos, escalas),
                 "Totales registrados incorrectos.")
        _afirmar(acceso["costo_ida_cop"] == viaje["ida"]["costo_cop"] and
                 acceso["costo_regreso_cop"] == viaje["regreso"]["costo_cop"] and
                 acceso["duracion_ida_min"] == viaje["ida"]["duracion_min"] and
                 acceso["duracion_regreso_min"] == viaje["regreso"]["duracion_min"] and
                 acceso["escalas_ida"] == viaje["ida"]["escalas"] and
                 acceso["escalas_regreso"] == viaje["regreso"]["escalas"],
                 "Los totales por trayecto son incorrectos.")
        _afirmar(acceso["datos_pasajero"]["nombre"] == nombre,
                 "No se descifraron los datos del pasajero.")
        almacenado = gestor.base_datos_reservas[codigo]
        _afirmar("datos_pasajero" not in almacenado and
                 nombre not in repr(almacenado) and token not in repr(almacenado),
                 "Se revelaron datos o token confidenciales.")
        nonce = almacenado["datos_pasajero_cifrados"]["nonce"]
        _afirmar(nonce not in nonces, "Se reutilizó un nonce.")
        nonces.add(nonce)
        accesos.append((codigo, token))

    # Manipulaciones del regreso y de totales se bloquean por AAD.
    codigo, token = accesos[0]
    registro = gestor.base_datos_reservas[codigo]
    paquete = registro["datos_pasajero_cifrados"]
    metadatos = GestorReservas._metadatos(registro)
    for campo, valor in (("itinerario_regreso", ["Bogotá", "Pereira"]),
                         ("costo_regreso_cop", 1),
                         ("duracion_regreso_min", 1),
                         ("escalas_regreso", 5),
                         ("tipo_viaje", "solo_ida")):
        alterados = deepcopy(metadatos)
        alterados[campo] = valor
        _debe_fallar(lambda m=alterados: cifrado.descifrar(paquete, m),
                     ErrorSeguridad, "AAD alterado: " + campo)
    _debe_fallar(lambda: gestor.buscar_reserva(codigo, "TOKEN_INCORRECTO"),
                 ErrorReserva, "token privado incorrecto")
    _debe_fallar(lambda: gestor.cancelar_reserva(codigo, "TOKEN_INCORRECTO"),
                 ErrorReserva, "cancelación no autorizada")
    original_nonce = paquete["nonce"]
    _afirmar(gestor.cancelar_reserva(codigo, token), "No se canceló ida y vuelta.")
    cancelada = gestor.buscar_reserva(codigo, token)
    _afirmar(cancelada["estado"] == "CANCELADA" and
             cancelada["tipo_viaje"] == "ida_vuelta" and
             cancelada["itinerario_regreso"] == casos[0][4] and
             cancelada["costo_cop"] == casos[0][5],
             "Se perdieron datos al cancelar ida y vuelta.")
    _afirmar(gestor.base_datos_reservas[codigo]["datos_pasajero_cifrados"]["nonce"]
             != original_nonce, "La cancelación no renovó el nonce.")
    _afirmar(not gestor.cancelar_reserva(codigo, token),
             "Se aceptó una segunda cancelación.")
    _afirmar(all(gestor.buscar_reserva(c, t)["estado"] == "CONFIRMADA"
                 for c, t in accesos[1:]),
             "La cancelación afectó otras reservas.")

    # Compatibilidad con registros antiguos (sin tipo_viaje, AAD original).
    codigo_antiguo, token_antiguo = "OLD001", "token_legado_prueba"
    legado = {
        "codigo_reserva": codigo_antiguo, "origen": "Bogotá",
        "destino": "Rionegro", "criterio": "rapida",
        "itinerario": ["Bogotá", "Rionegro"], "costo_cop": 210000,
        "duracion_min": 65, "tramos": 1, "escalas": 0,
        "estado": "CONFIRMADA"
    }
    viejo = dict(legado)
    viejo["datos_pasajero_cifrados"] = cifrado.cifrar({
        "nombre": "Reserva antigua", "documento": "OLD", "telefono": "3000000000"
    }, GestorReservas._metadatos(legado))
    viejo["verificador_acceso"] = gestor._verificador(codigo_antiguo, token_antiguo)
    gestor.base_datos_reservas[codigo_antiguo] = viejo
    _afirmar(gestor.buscar_reserva(codigo_antiguo, token_antiguo)["costo_cop"]
             == 210000, "No se pudo consultar la reserva antigua.")
    _afirmar(gestor.cancelar_reserva(codigo_antiguo, token_antiguo),
             "La reserva antigua no se puede cancelar.")
    _afirmar(gestor.buscar_reserva(codigo_antiguo, token_antiguo)["estado"]
             == "CANCELADA", "Reserva antigua alterada.")

    # La reserva no se guarda cuando existe solo la ida, pero no el regreso.
    grafo_solo_ida = GrafoVuelos()
    grafo_solo_ida.agregar_ciudad("Rionegro")
    grafo_solo_ida.agregar_ciudad("Bogotá")
    grafo_solo_ida.agregar_vuelo("Rionegro", "Bogotá", 100, 50)
    gestor_incompleto = GestorReservas(grafo_solo_ida, cifrado)
    _debe_fallar(lambda: gestor_incompleto.crear_reserva(
        "Rionegro", "Bogotá", "barata", "Prueba", "DOC", "3000000000",
        "ida_vuelta"), ErrorGrafo, "regreso imposible")
    _afirmar(len(gestor_incompleto.base_datos_reservas) == 0,
             "Se guardó una reserva parcial sin regreso.")
    _debe_fallar(lambda: gestor_incompleto.crear_reserva(
        "Rionegro", "Bogotá", "barata", "Prueba", "DOC", "3000000000",
        "otro_tipo"), ErrorReserva, "tipo de viaje inválido")
    _afirmar(len(gestor.base_datos_reservas) == len(casos) + 1,
             "La batería alteró el historial de ida y vuelta.")
    return {"ida_vuelta": len(casos), "nonces": len(nonces),
            "aad_rechazados": 5, "cancelaciones": 2,
            "legado": 1, "regreso_imposible": 1}


def ejecutar_pruebas_integrales() -> bool:
    """Actividad 31: valida fases 23-30 y la integración de la aplicación."""
    try:
        grafo = cargar_red_oficial()
        _afirmar(len(grafo.adyacencia) == 6, "El grafo no tiene seis ciudades.")
        _afirmar(grafo.numero_vuelos() == 13, "El grafo no tiene trece vuelos.")
        print("[OK] Actividad 23: grafo dirigido de 6 ciudades y 13 vuelos.")
        cantidad = _probar_busquedas(grafo)
        print("[OK] Actividades 24-26: {} búsquedas auditadas con DFS.".format(
            cantidad
        ))
        motores = [ServicioCifradoAES(forzar_respaldo=True)]
        if AES_DISPONIBLE:
            motores.insert(0, ServicioCifradoAES())
        for motor in motores:
            resultados = _probar_motor(grafo, motor)
            print("[OK] Motor {}: {} reservas de solo ida, {} nonces únicos, "
                  "{} rechazos, {} cancelación.".format(
                      motor.modo, resultados["reservas"], resultados["nonces"],
                      resultados["rechazos"], resultados["cancelaciones"]
                  ))
            regreso = _probar_ida_y_vuelta(grafo, motor)
            print("[OK] Motor {}: {} reservas ida y vuelta, {} nonces únicos, "
                  "{} alteraciones AAD bloqueadas, {} cancelaciones "
                  "(incluye legado), regreso imposible rechazado.".format(
                      motor.modo, regreso["ida_vuelta"], regreso["nonces"],
                      regreso["aad_rechazados"], regreso["cancelaciones"]
                  ))
        print("[OK] Actividades 27-30: reservas de ida y vuelta, registro, "
              "cifrado, autenticación, cancelación y errores.")
        print("RESULTADO FINAL: TODAS LAS PRUEBAS SUPERADAS.")
        return True
    except (ErrorGrafo, ErrorReserva, ErrorSeguridad, AssertionError,
            TypeError, ValueError) as error:
        print("[FALLO] Prueba integral: {}".format(error))
        return False


# ============================================================================
# BLOQUE 6 — INTERFAZ CLI (TAREA 21 DEL GANTT; TAREA 22 DE DRIVE)
# Y PUNTO DE ENTRADA (TAREA 31: PRUEBA FINAL)
# ============================================================================
def _leer(mensaje: str) -> str:
    """Lee texto interactivo sin eliminar el manejo de errores del menú."""
    return input(mensaje).strip()


def _mostrar_ruta(resultado: Dict[str, Any]) -> None:
    """Imprime itinerario, tarifa, minutos y escalas."""
    print("Ruta: {}".format(" -> ".join(resultado["itinerario"])))
    print("Costo: {:,} COP | Duración: {} min | Tramos: {} | Escalas: {}".format(
        resultado["costo_cop"], resultado["duracion_min"],
        resultado["tramos"], resultado["escalas"]
    ))


def _mostrar_viaje(viaje: Dict[str, Any]) -> None:
    """Imprime cada sentido y el total combinado de un viaje."""
    print("\nTIPO DE VIAJE: {}".format(
        "IDA Y VUELTA" if viaje["tipo_viaje"] == "ida_vuelta" else "SOLO IDA"
    ))
    print("--- IDA ---")
    _mostrar_ruta(viaje["ida"])
    if viaje["regreso"] is not None:
        print("--- REGRESO ---")
        _mostrar_ruta(viaje["regreso"])
        print("--- TOTAL DEL VIAJE ---")
        print("Total: {:,} COP | {} min | {} vuelos | {} escalas".format(
            viaje["costo_cop"], viaje["duracion_min"],
            viaje["tramos"], viaje["escalas"]
        ))


def _mostrar_reserva(registro: Dict[str, Any]) -> None:
    """Muestra los trayectos de una reserva consultada y sus totales."""
    tipo = registro.get("tipo_viaje", "solo_ida")
    print("Reserva {} | Estado: {} | Criterio: {}".format(
        registro["codigo_reserva"], registro["estado"], registro["criterio"]
    ))
    if tipo == "ida_vuelta":
        ida = {
            "itinerario": registro["itinerario"],
            "costo_cop": registro["costo_ida_cop"],
            "duracion_min": registro["duracion_ida_min"],
            "tramos": registro["tramos_ida"],
            "escalas": registro["escalas_ida"],
        }
        vuelta = {
            "itinerario": registro["itinerario_regreso"],
            "costo_cop": registro["costo_regreso_cop"],
            "duracion_min": registro["duracion_regreso_min"],
            "tramos": registro["tramos_regreso"],
            "escalas": registro["escalas_regreso"],
        }
        _mostrar_viaje({
            "tipo_viaje": "ida_vuelta", "ida": ida, "regreso": vuelta,
            "costo_cop": registro["costo_cop"],
            "duracion_min": registro["duracion_min"],
            "tramos": registro["tramos"], "escalas": registro["escalas"]
        })
    else:
        print("--- SOLO IDA ---")
        _mostrar_ruta(registro)
    pasajero = registro["datos_pasajero"]
    print("Pasajero: {} | Documento: {} | Teléfono: {}".format(
        pasajero["nombre"], pasajero["documento"], pasajero["telefono"]
    ))


def menu_interactivo(grafo: GrafoVuelos,
                     gestor: GestorReservas) -> None:
    """Ofrece las seis operaciones y controla las entradas incorrectas."""
    if gestor.cifrado.modo == MODO_RESPALDO:
        print("[AVISO] Cifrado de respaldo educativo; no usar datos personales reales.")
    while True:
        print("\n" + "=" * 58)
        print(" SISTEMA DE RESERVAS DE VUELOS | EQUIPO 3 ")
        print("1. Ver red de ciudades y vuelos disponibles")
        print("2. Buscar ruta óptima y reservar")
        print("3. Ver todos los caminos posibles (DFS)")
        print("4. Consultar y descifrar reserva")
        print("5. Cancelar reserva")
        print("6. Ejecutar pruebas automáticas (Actividades 23 a 30)")
        print("0. Salir")
        try:
            opcion = _leer("Opción: ")
            if opcion == "0":
                print("Sesión finalizada.")
                return
            if opcion == "1":
                print(grafo.mostrar_grafo())
            elif opcion == "2":
                origen = _leer("Origen: ").title()
                destino = _leer("Destino: ").title()
                print("Criterio: 1=barata | 2=rapida | 3=menos_escalas")
                eleccion = _leer("Criterio: ")
                criterio = {"1": "barata", "2": "rapida",
                            "3": "menos_escalas"}.get(eleccion, eleccion.lower())
                print("Tipo de viaje: 1=Solo ida | 2=Ida y vuelta")
                seleccion_viaje = _leer("Tipo de viaje [1]: ").lower()
                tipos = {"": "solo_ida", "1": "solo_ida", "2": "ida_vuelta",
                         "solo_ida": "solo_ida", "ida_vuelta": "ida_vuelta"}
                if seleccion_viaje not in tipos:
                    raise ErrorReserva("Seleccione 1 (solo ida) o 2 (ida y vuelta).")
                tipo_viaje = tipos[seleccion_viaje]
                viaje = buscar_viaje(grafo, origen, destino, criterio, tipo_viaje)
                _mostrar_viaje(viaje)
                if _leer("¿Confirmar reserva? (s/n): ").lower() == "s":
                    nombre = _leer("Nombre del pasajero: ")
                    documento = _leer("Documento: ")
                    telefono = _leer("Teléfono: ")
                    codigo, token = gestor.crear_reserva(
                        origen, destino, criterio, nombre, documento, telefono,
                        tipo_viaje
                    )
                    print("[CONFIRMADA] {} | Código: {}".format(
                        "IDA Y VUELTA" if tipo_viaje == "ida_vuelta" else "SOLO IDA",
                        codigo))
                    print("TOKEN PRIVADO (guardar; se muestra una vez): {}".format(token))
            elif opcion == "3":
                origen = _leer("Origen: ").title()
                destino = _leer("Destino: ").title()
                caminos = buscar_todos_los_caminos(grafo, origen, destino)
                if not caminos:
                    print("No existe una ruta entre esas ciudades.")
                else:
                    print("Se encontraron {} caminos simples.".format(len(caminos)))
                    for numero, resultado in enumerate(caminos, 1):
                        print("Alternativa {}:".format(numero))
                        _mostrar_ruta(resultado)
            elif opcion == "4":
                codigo = _leer("Código de 6 caracteres: ").upper()
                token = _leer("Token privado de consulta: ")
                registro = gestor.buscar_reserva(codigo, token)
                _mostrar_reserva(registro)
            elif opcion == "5":
                codigo = _leer("Código a cancelar: ").upper()
                token = _leer("Token privado de consulta: ")
                registro = gestor.buscar_reserva(codigo, token)
                if registro["estado"] == "CANCELADA":
                    print("La reserva ya estaba cancelada.")
                    continue
                print("Se cancelará {} la reserva {}.".format(
                    "IDA Y REGRESO de" if registro.get("tipo_viaje") ==
                    "ida_vuelta" else "", registro["codigo_reserva"]))
                if _leer("¿Confirmar cancelación? (s/n): ").lower() != "s":
                    print("Cancelación descartada; la reserva sigue activa.")
                    continue
                if gestor.cancelar_reserva(codigo, token):
                    print("Reserva cancelada y autenticación renovada.")
                else:
                    print("La reserva ya estaba cancelada.")
            elif opcion == "6":
                ejecutar_pruebas_integrales()
                print("Las pruebas se hicieron en un historial aislado.")
            else:
                print("Opción inválida. Elija una opción de 0 a 6.")
        except (ErrorGrafo, ErrorReserva, ErrorSeguridad, ValueError) as error:
            print("[AVISO] {}".format(error))
        except (EOFError, KeyboardInterrupt):
            print("\nEntrada interrumpida. Cerrando el menú con seguridad.")
            return


def main() -> int:
    """Ofrece prueba final o menú; acepta parámetros opcionales de terminal."""
    if len(sys.argv) > 1:
        argumento = sys.argv[1].strip().lower()
        if argumento == "--test":
            return 0 if ejecutar_pruebas_integrales() else 1
        if argumento == "--menu":
            grafo_menu = cargar_red_oficial()
            menu_interactivo(grafo_menu, GestorReservas(grafo_menu))
            return 0
        print("Uso: python sistema_reservas_vuelos.py [--test | --menu]")
        return 2

    grafo = cargar_red_oficial()
    gestor = GestorReservas(grafo)
    print("SISTEMA INTEGRADO DE VUELOS | PYTHON 3.7+")
    print("Motor de seguridad: {}".format(gestor.cifrado.modo))
    if gestor.cifrado.modo == MODO_RESPALDO:
        print("[AVISO] Respaldo educativo HMAC-SHA256, no equivalente a AES.")
        print("[AVISO] No usar este modo con datos personales reales.")
    while True:
        try:
            print("\n1. Prueba Final Automática (Actividad 31)")
            print("2. Menú Interactivo")
            print("0. Salir")
            opcion = _leer("Seleccione: ")
            if opcion == "1":
                return 0 if ejecutar_pruebas_integrales() else 1
            if opcion == "2":
                menu_interactivo(grafo, gestor)
                return 0
            if opcion == "0":
                print("Sesión finalizada.")
                return 0
            print("Opción no reconocida. Ingrese 0, 1 o 2.")
        except (EOFError, KeyboardInterrupt):
            print("\nSesión finalizada.")
            return 0


if __name__ == "__main__":
    sys.exit(main())
