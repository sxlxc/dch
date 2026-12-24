module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ChordInsert
public import DCH.Unified.Merger.DisjointCoreCreate.CutHeight
public import DCH.Merger.RenewedSpacing
import Mathlib.Tactic

/-! An open certificate gap may already meet old cuts. If none is
wholly contained in the gap, the run of unprotected vertices gives
one legal additional chord and enforces the four-vertex bound. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Chord
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}


open Set MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {m : MarkerGap S T H} {k : Shortcut}

def Exterior (m : MarkerGap S T H) :=
  ∀ k ∈ H, ∃ x ∈ k.extent (upperClosure T), x ∉ m.slab

theorem Exterior.guards (a : Exterior m) :
    ∃ E : Finset Point, guarded T H E = H ∧ ∀ q ∈ E, q.1 ∉ m.slab := by
  choose x hx off using a
  let E := H.attach.image fun v => (x v.1 v.2, (0 : ℝ))
  refine ⟨E,Finset.filter_true_of_mem ?_,?_⟩
  · intro k mk
    exact ⟨(x k mk,0),Finset.mem_image.mpr ⟨⟨k,mk⟩,Finset.mem_attach ..,rfl⟩,hx k mk⟩
  intro q mq
  obtain ⟨⟨k,mk⟩,_,rfl⟩ := Finset.mem_image.mp mq
  exact off _ mk

theorem legal_chord (a : Exterior m) (run : m.guardedCut H = some k) :
    Defines (m.eligible H) k ∧ k.effective T ∧
      k.Local (upperClosure S) (upperClosure T) ∧ StrictLocal k S T ∧
      k.extent (upperClosure T) ⊆ m.slab ∧
      ∀ u ∈ H, Disjoint (k.extent (upperClosure T)) (u.extent (upperClosure T)) := by
  obtain ⟨E,same,outside⟩ := a.guards
  have spec := guardedCut_spec m E outside
  dsimp only at spec
  rw [same,run] at spec
  obtain ⟨points,eff,valid,small,away⟩ := spec
  exact ⟨points,eff,valid,Cuts.strictLocal_of_vertices
    (mem_vertices.mp (List.mem_filter.mp points.left).1).1
    (mem_vertices.mp (List.mem_filter.mp points.right).1).1 eff valid,small,away⟩

theorem separate (a : Exterior m) (run : m.guardedCut H = some k)
    (old : (H : Set Shortcut).PairwiseDisjoint (fun u => u.extent (upperClosure T))) :
    (↑(insert k H) : Set Shortcut).PairwiseDisjoint (fun u => u.extent (upperClosure T)) := by
  have off := (legal_chord a run).2.2.2.2.2
  intro u mu v mv diff
  rcases Finset.mem_insert.mp mu with rfl | hu <;> rcases Finset.mem_insert.mp mv with rfl | hv
  · contradiction
  · exact off v hv
  · exact (off u hu).symm
  exact old hu hv diff

def passes (m : MarkerGap S T H) (G : Finset Shortcut) :=
  ∀ a ∈ ClippedChain T G, ∀ b ∈ ClippedChain T G, ∀ c ∈ ClippedChain T G,
  ∀ d ∈ ClippedChain T G, ∀ e ∈ ClippedChain T G,
  a.1 < b.1 → b.1 < c.1 → c.1 < d.1 → d.1 < e.1 →
  ¬ (m.lo.1 < a.1 ∧ e.1 < m.hi.1)

theorem four (a : Exterior m)
    (old : (H : Set Shortcut).PairwiseDisjoint (fun u => u.extent (upperClosure T))) :
    passes m (H ∪ (m.guardedCut H).toFinset) := by
  obtain ⟨E,same,outside⟩ := a.guards
  have eq : renewed {m} E = H ∪ (m.guardedCut H).toFinset := by
    simp [renewed,same]
  rw [←eq]
  have dis : (renewed {m} E : Set Shortcut).PairwiseDisjoint
      (fun u => u.extent (upperClosure T)) := by
    rw [eq]
    cases z : m.guardedCut H with
    | none => simpa using old
    | some k => simpa using separate a z old
  intro p mp q mq r mr s ms t mt
  exact renewed_gap_spacing (Finset.mem_singleton_self _) dis outside mp mq mr ms mt

theorem chord_of_run {τ : Params} (a : Exterior m)
    (entry : m.eligible H = l.eval τ :: vs.map (Loc.eval τ) ++ [r.eval τ])
    (nonempty : vs ≠ []) :
    ∃ k, m.guardedCut H = some k ∧ k.left = l.eval τ ∧ k.right = r.eval τ ∧
      k.effective T ∧ StrictLocal k S T := by
  have order : (m.eligible H).Pairwise (fun p q => p.1 < q.1) :=
    ((upperChain_increasing T).filter _).filter _
  rw [entry,List.cons_append] at order
  have less : (l.eval τ).1 < (r.eval τ).1 :=
    (List.pairwise_cons.mp order).1 _ (by simp)
  let k : Shortcut := ⟨l.eval τ,r.eval τ,less⟩
  have run : m.guardedCut H = some k := by
    rw [guardedCut,entry]
    cases vs with
    | nil => contradiction
    | cons v vs =>
      cases vs with
      | nil => simp [cutRun,k,less]
      | cons z zs => simp [cutRun,k,less]
  have facts := legal_chord a run
  exact ⟨k,run,rfl,rfl,facts.2.1,facts.2.2.2.1⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Chord
