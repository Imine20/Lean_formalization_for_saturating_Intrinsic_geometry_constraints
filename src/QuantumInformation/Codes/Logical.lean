import QuantumInformation.Codes.Logical.LogicalOperators
import QuantumInformation.Codes.Logical.LogicalOperatorCoset
import QuantumInformation.Codes.Logical.LogicalGates
import QuantumInformation.Codes.Logical.LogicalGateGroup
import QuantumInformation.Codes.Logical.LogicalCliffordAction
import QuantumInformation.Codes.Logical.CodeDistance

/-!
# Core: logical-operator theory

Logical operators, their cosets, logical gates, the Clifford action on logicals,
and code distance (distance is fundamentally a property of nontrivial logicals —
`chainWeight_lower_bound_transfers` etc.).
-/
