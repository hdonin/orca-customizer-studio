# Security Policy — Orca Customizer Studio

Orca Customizer Studio maintains a strict **Low risk** security profile in OrcaSlicer 2.5+:

- **100% Offline**: Zero network calls (`urllib`, `http`, `socket` are never used).
- **Zero External Processes**: Never invokes shell commands or `ctypes`.
- **Read-Only Host Access**: Only reads active printer bed dimensions and UI language from `orca.host`.
- **Safe DOM Rendering**: Zero `.innerHTML` usage; `.TTF`/`.SVG` files are read strictly in-memory via browser `FileReader`.
