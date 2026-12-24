module
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Payment
import Mathlib.Tactic

/-! Split off new events while keeping selected markers with the
stationary payload and locating all exact dividers on the older frame. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Decode
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine
open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)} {s v : State} {g h f : Heap} {b : Bool}
  {z : SiteData} {p q : Word} {j : Job S T H} {d : BandJob} {i : ℕ}
open GuardWindowBridge Schedule
variable {e f' : EdgeEquality S T H}
  {js more : List (Job S T H)} {os xs ys : List Op}
  {rs : List (Report S T H)} {bs : List (StoredBand S T H)}

open DisjointCoreBack
variable {prior fresh : List Event} {base : Heap} {batch : List ℕ} {done : List SiteData}

theorem split_events (inc : CertRefine.Seed.Contains h base) (log : Contact.Log g (fresh ++ prior))
    (all : Region g base (fresh.flatMap eventRows ++ batch ++ os.filterMap Op.spare ++
      done.flatMap SiteData.ids))
    (read : ∀ i ∈ fresh, DividerAt h g i) :
    ∃ rest phy, Split g (Emit.eventHeap fresh) rest ∧
      Region rest phy (batch ++ os.filterMap Op.spare ++ done.flatMap SiteData.ids) ∧
      Region phy base (dividers fresh) ∧ ∀ item ∈ fresh,
        item.row 2 = .ptr item.query.sep ∧
        SymbolicBridgeSearch.SymSepRow phy item.query.sep item.query.z ∧ DividerAt h phy item := by
  have live : Region g base
      (fresh.map Event.slot ++ (dividers fresh ++ (batch ++ os.filterMap Op.spare ++
        done.flatMap SiteData.ids))) := by
    apply all.perm
    apply List.perm_iff_count.mpr
    intro i
    simp only [List.count_append,(event_rows_perm fresh).count_eq i]
    omega
  obtain ⟨rest,split,rows⟩ := log.prefix_split live
  obtain ⟨phy,sites,extra⟩ := rows.move.partition
  refine ⟨rest,phy,split,sites,extra,?_⟩
  intro item mem
  have key : item.query.sep ∈ phy := (extra.domain _).mpr (.inl (List.mem_map_of_mem mem))
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp key
  have atPhy : DividerAt h phy item :=
    (read _ mem).move (rd.trans ((swapSplit split).read (sites.keep _ _ rd)).symm)
  have ok := atPhy.valid (fun _ _ rd => extra.keep _ _ (inc _ _ rd))
  exact ⟨ok.1,ok.2,atPhy⟩


end DCH.Unified.Merger.PhysMergerFinal.Start.Decode
