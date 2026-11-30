# AeroGraph — Sistema de rutas aéreas y reservas de vuelos

**Equipo 3 · Matemáticas Discretas II**  
**Integrantes:** David, Samuel, Luis y Juan José

Este repositorio contiene **los dos códigos principales del proyecto académico**:

| Archivo | Descripción |
| --- | --- |
| [`index.html`](./index.html) | **Código de la página web:** interfaz minimalista e interactiva hecha con HTML5, CSS3 y JavaScript ES6+; grafos, búsqueda y visualización de rutas, reservas de solo ida e ida y vuelta, consulta, cancelación y demostraciones de seguridad AES-256-GCM con Web Crypto API. |
| [`sistema_reservas_vuelos.py`](./sistema_reservas_vuelos.py) | **Código del sistema en Python:** grafo dirigido ponderado, Dijkstra para precio y duración, BFS para menos escalas, DFS para caminos simples, gestor de reservas y pruebas de cifrado, autenticación y cancelación. |

## ¿Qué hace el proyecto?

AeroGraph modela una red aérea de **6 ciudades y 13 vuelos dirigidos**, cada uno con precio en pesos colombianos (COP) y duración en minutos. Los valores de vuelos son **simulados con fines académicos**, no tarifas comerciales.

El usuario puede:

1. Encontrar la **ruta más barata** mediante **Dijkstra** por costo acumulado.
2. Encontrar la **ruta más rápida** mediante **Dijkstra** por duración total.
3. Obtener la ruta con **menos escalas** mediante **BFS** (búsqueda en anchura).
4. Examinar **todos los caminos simples** con **DFS** (búsqueda en profundidad).
5. Seleccionar **solo ida** o **ida y vuelta**. Al ser un grafo dirigido, el regreso se calcula de manera independiente.
6. Crear, consultar y **cancelar reservas** con un código alfanumérico único de 6 caracteres y un token privado.
7. Estudiar la protección de datos con **AES-256-GCM** y datos asociados autenticados (AAD).

### Ejemplo de búsqueda por menor precio

- **Ida, Rionegro → Bogotá:** Rionegro → Pereira → Cali → Bogotá = **240.000 COP**.
- **Regreso, Bogotá → Rionegro:** vuelo directo = **210.000 COP**.
- **Total ida y vuelta:** **450.000 COP**.

## Abrir la página web

1. Descarga `index.html`.
2. Ábrelo en un navegador actualizado (preferiblemente Chrome o Edge).
3. Elige origen, destino, tipo de viaje y criterio. Pulsa **Buscar ruta**.
4. Para reservar, selecciona **Reservar esta ruta**, utiliza datos ficticios y guarda **código y token**.
5. Consulta y cancela desde **Mis reservas**.

La página está en un único archivo, **sin Node.js ni servidor propio**. Las funciones criptográficas necesitan un **contexto seguro** en el navegador; al publicarla con GitHub Pages se ejecuta mediante HTTPS. El guardado de reservas es local al navegador cuando el almacenamiento está disponible.

## Ejecutar el programa Python

Requisito: **Python 3.7 o superior**.

```bash
python sistema_reservas_vuelos.py
```

Para abrir el menú directamente:

```bash
python sistema_reservas_vuelos.py --menu
```

Para ejecutar las pruebas integrales:

```bash
python sistema_reservas_vuelos.py --test
```

**Cifrado en Python:** si el entorno tiene instalada una versión compatible de la biblioteca `cryptography`, el programa utiliza **AES-256-GCM**. Si no está disponible, utiliza un **mecanismo de respaldo educativo HMAC-SHA256**, que **no es AES ni está recomendado para sistemas reales**. La aplicación Python no conserva las reservas al cerrar el proceso.

## Organización del código

- **Grafo y vuelos:** representación dirigida y ponderada de ciudades y conexiones.
- **Algoritmos:** Dijkstra, BFS y DFS en Python y JavaScript.
- **Reservas:** registro, búsqueda y cancelación de viajes de solo ida e ida y vuelta.
- **Seguridad:** cifrado autenticado de datos de pasajero y verificación con token privado.
- **Calidad:** pruebas automáticas de rutas, integridad y operaciones de reserva.
- **Planificación:** funcionalidades alineadas con las **31 tareas del Diagrama de Gantt del Equipo 3**.

## Publicación con GitHub Pages

Una vez creados los archivos en la raíz de un repositorio público de GitHub:

1. Entra a **Settings → Pages** del repositorio.
2. En **Build and deployment**, selecciona **Deploy from a branch**.
3. Elige **main / (root)** y guarda.
4. Abre la dirección HTTPS de Pages que GitHub indique; detectará `index.html` automáticamente.

## Alcance y seguridad

> **Proyecto universitario y demostrativo.** No se conecta con aerolíneas, pasarelas de pago ni sistemas de reserva reales. No uses nombres, documentos, teléfonos, contraseñas o tokens reales para probarlo. La versión web y la versión Python tienen almacenamientos independientes y no sincronizan reservas entre sí. No es un servicio de reservas de producción.

Desarrollado por **David, Samuel, Luis y Juan José** — **Equipo 3**, Matemáticas Discretas II.
