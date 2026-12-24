module
public import DCH.Unified.Merger.TwoPhaseEngine.CandidateSource
public import DCH.Unified.Merger.TwoPhaseEngine.PauseStack
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Second
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp Overlay CertRefine Fusion Refine
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {tab : CandidateTable T}
  {b : Bool} {τ : Params} {f : Heap} {x : Data} {s : State} {limit m : ℕ}
  {j : Refine.Job T S H} {js : List (Refine.Job T S H)} {done : List SiteData}

def Vacant (tab : CandidateTable T) (b : Bool) (τ : Params) (f : Heap) (limit : ℕ) :
    Context T S H := fun s js done _ =>
  Refine.Layout f s js done ∧ s.size ≤ limit ∧
  ∃ g, Pushed (!b) g .nil s.heap (js.map Refine.Job.z).reverse ∧
    ∀ j ∈ js, ∃ block : HeldSegment S H tab, ∃ z, j = initialJob block z ∧
      CandidateModels (!b) τ block z ∧ block.a.point.1 < block.b.point.1 ∧ z.inner = [] ∧
      saved s (arg 1) = z.flags ∧ saved s (arg 4) = {z with closed := false}.flags ∧
      ∀ l, l ∈ z.lo.line ∨ l ∈ z.hi.line → g.lookup l.addr = some (lineRow l)

theorem Vacant.empty (pre : Vacant tab b τ f limit s (j::js) done m) :
    j.z.entries = [] ∧ j.z.handle = .nil ∧ j.state.rows.size = 0 := by
  obtain ⟨_,_,_,_,ok⟩ := pre
  obtain ⟨block,z,rfl,model,lt,nil,_⟩ := ok j List.mem_cons_self
  have es : z.entries = [] := by simp [SiteData.entries,nil]
  have tr : ∃ c, SplitterFast.fastSplitter.closed z.handle z.entries c z.splitterPhi z.storage :=
    ⟨_,model.2.2.2.2.2⟩
  rw [es] at tr
  have len := congrArg List.length (job_rows model lt.le).2
  refine ⟨es,(SplitterFast.closed_empty tr.choose_spec).1,?_⟩
  simp only [List.length_map,OracleArray.Slice.length_items] at len
  exact len.symm.trans (congrArg List.length nil)

theorem Vacant.maintains (x : Data) (b : Bool) (τ : Params) (f : Heap) (limit : ℕ) :
    Maintains x b τ f limit (Vacant (S:=S) (H:=H) tab b τ f limit) := by
  refine ⟨fun h => ⟨h.1,h.2.1⟩,?_,?_,?_⟩
  · intro s j js done fuel pre
    have nil := pre.empty.2.1
    obtain ⟨layout,size,g,stack,ok⟩ := pre
    refine ⟨by rw [Job.cap,ite_eq_left nil];exact size,?_⟩
    obtain ⟨block,z,rfl,model,lt,emp,one,four,lines⟩ := ok j List.mem_cons_self
    obtain ⟨_,nd,_,_,head,zero,_⟩ := layout
    rw [List.map_cons,List.reverse_cons] at stack
    rw [footprint,List.map_cons,List.cons_append,List.flatMap_cons] at nd
    have reads : Access.Reads g [] z := by
      have lo : z.lo.kind = .equality := model.1.1
      have hi : z.hi.kind = .equality := model.2.1.1
      exact ⟨by simp [ShadowNeighbors],by simp [facingLine,lo,hi]⟩
    exact candidate_source stack head zero ⟨one,four⟩ model lt (.inr emp) reads (by simp [emp])
      (List.nodup_append.mp nd).1 lines
  · intro s j js done fuel w g n t k y q stop pre _ go park
    obtain ⟨empty,nil,_⟩ := pre.empty
    obtain ⟨layout,size,h,stack,ok⟩ := pre
    rw [List.map_cons,List.reverse_cons] at stack
    obtain ⟨h',inc,more⟩ := park.stack stack empty
    rw [Job.cap,ite_eq_left nil] at go
    refine ⟨layout.pause park,go.output_size.trans size,h',more,?_⟩
    intro a ma
    obtain ⟨block,z,eq,model,lt,emp,one,four,lines⟩ := ok a (.tail _ ma)
    refine ⟨block,z,eq,model,lt,emp,?_,?_,fun _ m => inc _ _ (lines _ m)⟩
    · rw [park.1,Function.update_of_ne (by decide : arg 1 ≠ arg 3)]
      simp (disch := apply slots_ne;decide) only [reg_saved,Phase.ready,Store.put,Function.update_of_ne]
      exact one
    rw [park.1,Function.update_of_ne (by decide : arg 4 ≠ arg 3)]
    simp (disch := apply slots_ne;decide) only [reg_saved,Phase.ready,Store.put,Function.update_of_ne]
    exact four
  intro s j js done fuel w g n t k i l r c q pre _ _ _ free
  have lt : i < j.state.rows.size := free.real.2
  rw [pre.empty.2.2] at lt
  exact (Nat.not_lt_zero _ lt).elim

end DCH.Unified.Merger.TwoPhaseEngine.Second
