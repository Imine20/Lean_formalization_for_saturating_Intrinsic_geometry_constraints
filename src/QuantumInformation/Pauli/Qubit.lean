import QuantumInformation.Pauli.SingleQubit
import QuantumInformation.Pauli.Qubit.Operator
import QuantumInformation.Pauli.Qubit.Element
import QuantumInformation.Pauli.Qubit.Notation
import QuantumInformation.Pauli.Qubit.TransversalConjugation
import QuantumInformation.Pauli.Qubit.Commutation
import QuantumInformation.Pauli.Qubit.CommutationTactics
import QuantumInformation.Pauli.Qubit.Representation

/-!
# The N-Qubit Pauli Group

This module is a thin “barrel import” that re-exports the n-qubit Pauli operator
and group development from smaller files:

- `QuantumInformation.Pauli.Qubit.Operator`
- `QuantumInformation.Pauli.Qubit.Element`
- `QuantumInformation.Pauli.Qubit.Notation` (scoped `σ[XZIX]`
  construction notation, `open scoped Pauli`)
- `QuantumInformation.Pauli.Qubit.TransversalConjugation`
- `QuantumInformation.Pauli.Qubit.Commutation`
- `QuantumInformation.Pauli.Qubit.CommutationTactics` (tactics
  `pauli_comm_componentwise`, `pauli_comm_even_anticommutes`)
- `QuantumInformation.Pauli.Qubit.Representation`
-/
