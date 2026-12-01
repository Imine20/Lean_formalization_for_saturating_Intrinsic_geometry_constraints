import QuantumInformation.Codes.Stabilizer
import QuantumInformation.Codes.Logical
import QuantumInformation.Codes.CSS
import QuantumInformation.Codes.Notation

/-!
# Framework.Core

Abstract stabilizer-formalism content, split into three buckets:
- `QuantumInformation.Codes.Stabilizer` — stabilizer-group + codespace +
  centralizer
- `QuantumInformation.Codes.Logical` — logical-operator theory + code
  distance
- `QuantumInformation.Codes.CSS` — CSS-code theory
- `QuantumInformation.Codes.Notation` — scoped `Code[[n, k]]` /
  `Code[[n, k, d]]` type notation for the bundled codes
-/
