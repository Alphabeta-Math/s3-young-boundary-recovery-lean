import Lean
open Lean Elab Command
namespace ReadOnlyAudit
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.allImportedModuleNames[i.toNat]!
  | none => .anonymous
partial def boundary (env : Environment) (own : Name) (todo : List Name)
    (seen : NameSet := {}) (refs : NameSet := {}) (locals : NameSet := {}) : NameSet × NameSet :=
  match todo with
  | [] => (refs,locals)
  | n :: ns =>
    if seen.contains n then boundary env own ns seen refs locals else
    let seen := seen.insert n
    if moduleOf env n == own then
      match env.find? n with
      | some ci =>
        let cs := (ci.value? (allowOpaque := true)).map Expr.getUsedConstants |>.getD #[]
        boundary env own (cs.toList ++ ns) seen refs (locals.insert n)
      | none => boundary env own ns seen refs locals
    else boundary env own ns seen (refs.insert n) locals
def namesJson (xs : NameSet) : Json := toJson (xs.toArray.map Name.toString)
def refsJson (env : Environment) (xs : NameSet) : Json :=
  toJson (xs.toArray.map fun n => Json.mkObj [("declaration",toJson n.toString), ("module",toJson (moduleOf env n).toString)])
unsafe def main : IO Unit := do
  let names : Array Name := #[
Name.mkSimple "YoungSubgroupHasNoSubnormalChain",
Name.mkSimple "RightCosetPartitionAndPhasePreservingBranch",
Name.mkSimple "ActualParabolicSpecialization",
Name.mkSimple "ParabolicCellStabilizerEvaluation",
Name.mkSimple "EvaluatedMackeyInclusionAndProjectionMaps",
Name.mkSimple "FullSixVectorMackeyEvaluation",
Name.mkSimple "IdentitySectorOrbitNormalization",
Name.mkSimple "BalancedSummandHilbertIsometries",
Name.mkSimple "RefinementToTheDesiredInstrument",
Name.mkSimple "NecessaryCosetFrameCorrection",
Name.mkSimple "UndecoratedKrausSumIsNotTheCosetUnitary",
Name.mkSimple "EligibleTrivialSourceDotAndIneligibleSubgroupDot",
Name.mkSimple "ExactEvaluatedDiagram",
Name.mkSimple "EvaluatedTraceCompositeOnTheCosetC",
Name.mkSimple "DiagramDualAndHilbertAdjointDifferForComplexDots",
Name.mkSimple "ExplicitFlatBasisConfiguration",
Name.mkSimple "EndpointOrbitSizesAndAmplitudes",
Name.mkSimple "LocalChecksSpecifyExactlyTheEndpointCodes",
Name.mkSimple "TopVertexPotentialUpdate",
Name.mkSimple "UniqueFlatPotentialReconstruction",
Name.mkSimple "VertexGaugePotentialActionAndEndpointOrbits",
Name.mkSimple "TopEdgeProjectorScalarCompression",
Name.mkSimple "BothEndpointCodesHaveQuantumDistanceThree",
Name.mkSimple "CorrelatedTwoEdgeMarginalDoesNotRevealTheQubit",
Name.mkSimple "TwoEdgeErasureGraphProperties",
Name.mkSimple "WeightThreeLogicalSignOperator",
Name.mkSimple "QutritCosetReadoutIsUnitary",
Name.mkSimple "CoarseCosetReadoutPreservesPhase",
Name.mkSimple "ExactFullLatticeBranchIdentity",
Name.mkSimple "SequentialMicroscopicWorkedBranch",
Name.mkSimple "RightBoundaryTranslationOfPotentials",
Name.mkSimple "FixedRecordSelectedTupleBijection",
Name.mkSimple "ParallelAcceptedComponentForAnUnknownQubit",
Name.mkSimple "ParallelProtectedEndpointPrototypeWithHonestCost",
Name.mkSimple "ReferenceEntangledParallelBranch",
Name.mkSimple "ParallelAndSequentialPreverificationResourceCounts",
Name.mkSimple "KnownInputRetryCostAndWidthDependentYield",
Name.mkSimple "BinaryAbortRetainsNonidentityCosetCoherence",
Name.mkSimple "CompletePhysicalQuantumInstrument",
Name.mkSimple "CompleteInstrumentRecordTree",
Name.mkSimple "DedicatedAncillaFaultAndExcludedCommonControl",
Name.mkSimple "OffDiagonalFaultTermsAreRejected",
Name.mkSimple "OneRightmostEdgeChangeIsRejected",
Name.mkSimple "HeraldedCoherentCorrectnessUnderOneFault",
Name.mkSimple "WrongReadoutRejectionAndScalarAcceptedPhase",
Name.mkSimple "TerminalMembershipRestoresMissingSelections",
Name.mkSimple "SingleFaultCertificateForTheParallelFastPath",
Name.mkSimple "FaultyBinaryAcceptReportIsFilteredByTerminalChecks",
Name.mkSimple "SharedClassicalControlCanInvalidateTheCertificate",
Name.mkSimple "CommonControllerUndetectedBellStateFlip",
Name.mkSimple "TriangularFluxAncillaExtraction",
Name.mkSimple "LocalCheckExtractionAndResourceCount",
Name.mkSimple "ExplicitVertexAndFluxAcceptedExtraction",
Name.mkSimple "TerminalFineRecordStorageCount",
Name.mkSimple "BinaryLudersVerifierAndCompletionDistinction",
Name.mkSimple "CompletelyEvaluatedNonstabilizerOutput",
Name.mkSimple "ExactFiniteConfigurationAudit",
Name.mkSimple "RowOnlyHolonomyEncodingHasWeightOneLogicalTranslation",
Name.mkSimple "FullPrefixMeasurementConcentratesUnknownState",
Name.mkSimple "QuantumCodeEncoding",
Name.mkSimple "LocalOperatorSupport",
Name.mkSimple "QuantumCodeDistance",
Name.mkSimple "FiniteKrausRepresentation",
Name.mkSimple "KnillLaflammeSyndromeRecovery",
Name.mkSimple "FiniteProjectiveMeasurement",
Name.mkSimple "FiniteQuantumInstrument",
Name.mkSimple "HeraldedVerificationContract",
Name.mkSimple "FiniteKrausQuantumOperations",
Name.mkSimple "PhysicalInstrumentQuantumMechanicsConnection"
  ]
  for n in names do
   withImportModules #[{module := (`Proofs ++ n)}] {} fun env => do
    let some ci := env.find? n | throw <| IO.userError s!"missing {n}"
    let own := moduleOf env n
    let (pv,ls) := boundary env own ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants |>.getD #[]).toList
    let (pt,_) := boundary env own ci.type.getUsedConstants.toList
    let j := Json.mkObj [("id",toJson n.toString),("module",toJson own.toString),
      ("hasValue",toJson ci.hasValue),("proofRefs",refsJson env pv),
      ("statementRefs",refsJson env pt),("locals",namesJson ls)]
    IO.println ("AUDIT " ++ j.compress)
end ReadOnlyAudit
#eval ReadOnlyAudit.main
