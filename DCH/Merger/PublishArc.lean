module

public import DCH.Merger.Machine.Publish
public import DCH.Merger.SpliceLocality
public import DCH.JoinDelete.Propagate
import Mathlib.Tactic

/-! Publication following bridge repair. The union predecessor comes from
an incoming mixed bridge or the matching original-chain predecessor. This
rule also works when the two input chains have common coordinates. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Publish
open Set PointerMachine FingerTree.Code
open scoped Classical

def Previous (V : Set Point) (p : Point) : Option Point → Prop
  | none => ∀ x ∈ V, p.1 ≤ x.1
  | some q => Adjacent V q p

theorem previous_unique {V : Set Point} (inj : InjOn Prod.fst V) {p : Point} {a b : Option Point}
    (ha : Previous V p a) (hb : Previous V p b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some y => exact (hb.2.2.1.not_ge (ha y hb.1)).elim
  | some x =>
    cases b with
    | none => exact (ha.2.2.1.not_ge (hb x ha.1)).elim
    | some y =>
      apply congrArg some
      apply inj ha.1 hb.1
      apply le_antisymm
      · exact le_of_not_gt fun lt => ha.2.2.1.not_ge (hb.2.2.2 x ha.1 lt)
      · exact le_of_not_gt fun lt => hb.2.2.1.not_ge (ha.2.2.2 y hb.1 lt)

theorem previous_of_cut {U : Finset Point} {pre post : List Point} {p : Point} (eq : UpperChain U = pre++p::post) :
    Previous (upperVertices U) p pre.getLast? := by
  have full : BaseChain (UpperChain U).toFinset (UpperChain U) := BaseChain.of_canonical (by simp)
  have cut : BaseChain (UpperChain U).toFinset (pre++p::post) := by rwa [←eq]
  have h := (links_valid cut).prev_ok
  have V : upperVertices (UpperChain U).toFinset = upperVertices U := by
    ext q
    rw [←mem_upperChain,←mem_upperChain,JoinDelete.upperChain_toFinset,JoinDelete.upperChain_vertices]
  simp only [JoinDelete.upperChain_toFinset] at V
  cases hs : pre.getLast? <;> simpa [Previous,links,hs,V] using h

def encode (loc : Point → ℕ) (q : Option Point) := (q.map (fun p => Word.ptr (loc p))).getD .nil

/-- Field eight is a predecessor in the chosen source list. Field two stores
the actual incoming union edge precisely when its left endpoint is absent
from that source. Locators may represent shared points on either side. -/
structure Routing (I : Inputs) (h : Storage) where
  loc : Point → ℕ
  source : Point → Bool
  injective : InjOn loc (upperVertices I.points)
  source_ok : ∀ p ∈ I.visible, p ∈ I.side (source p)
  rows : ∀ p ∈ I.visible, ∃ r prev bridge, h.lookup (loc p) = some r ∧
    r 8 = encode loc prev ∧ Previous (upperVertices (I.side (source p)).toFinset) p prev ∧
    r 2 = encode loc bridge ∧ ∀ q, bridge = some q ↔ Adjacent (upperVertices I.points) q p ∧ q ∉ I.side (source p)

namespace Routing
variable {I : Inputs} {h : Storage}

private theorem side_sub (I : Inputs) (d : Bool) : (I.side d).toFinset ⊆ I.points := by
  cases d <;> first | exact Finset.subset_union_left | exact Finset.subset_union_right

theorem resolve {I : Inputs} {d : Bool} {p : Point} (input : p∈I.side d) {prev bridge before : Option Point}
    (valid : Previous (upperVertices (I.side d).toFinset) p prev)
    (mixed : ∀ q, bridge=some q ↔ Adjacent (upperVertices I.points) q p ∧ q∉I.side d)
    (adj : Previous (upperVertices I.points) p before) : bridge.or prev=before := by
  let S := (I.side d).toFinset
  have shrink : upperClosure S ⊆ upperClosure I.points := upperClosure_mono (side_sub I _)
  have inS : p∈S := List.mem_toFinset.mpr input
  cases before with
  | none =>
    have own : Previous (upperVertices S) p none := by
      intro x hx
      obtain ⟨⟨a,ha,hax⟩,_⟩ := (Overlay.closure_iff_roof.mp (shrink hx.1)).1
      exact (adj a (mem_upperChain.mp ha)).trans hax
    have e := previous_unique upperVertex_x_injective valid own
    have nil : bridge = none := by
      cases hb : bridge with
      | none => rfl
      | some b =>
        have edge := ((mixed b).mp hb).1
        exact (edge.2.2.1.not_ge (adj _ edge.1)).elim
    simp [e,nil]
  | some q =>
    by_cases m : q ∈ I.side d
    · have own := adjacent_persists adj shrink (List.mem_toFinset.mpr m) inS
      have e := previous_unique (p:=p) (b:=some q) upperVertex_x_injective valid own
      have nil : bridge = none := by
        cases hb : bridge with
        | none => rfl
        | some b =>
          obtain ⟨edge,absent⟩ := (mixed b).mp hb
          have eq := previous_unique (a:=some b) (b:=some q) (p:=p) upperVertex_x_injective edge adj
          exact (absent (Option.some.inj eq ▸ m)).elim
      simp [e,nil]
    · have b := (mixed q).mpr ⟨adj,m⟩
      simp [b]

theorem step_record (R : Routing I h) {p : Point} (member : p ∈ I.visible) {before : Option Point}
    (adj : Previous (upperVertices I.points) p before) :
    ∃ r, h.lookup (R.loc p) = some r ∧ successor r = encode R.loc before := by
  obtain ⟨r,prev,bridge,lookup,lp,valid,lb,mixed⟩ := R.rows p member
  have selected := resolve (R.source_ok p member) valid mixed adj
  refine ⟨r,lookup,?_⟩
  rw [←selected]
  cases bridge <;> simp [successor,lb,lp,encode]

/-- Only the right guard's incoming link is read. With no guard the
initial cursor is the maintained right end of the union. -/
def starting (R : Routing I h) : Option Point → Word
  | none => encode R.loc I.visible.getLast?
  | some p => ((h.lookup (R.loc p)).map successor).getD .nil

theorem start_correct (R : Routing I h) {pre tail : List Point} (eq : I.visible = pre++tail) :
    R.starting tail.head? = encode R.loc pre.getLast? := by
  cases tail with
  | nil => simp [starting,eq]
  | cons p ps =>
    have hp : p ∈ I.visible := eq ▸ List.mem_append_right _ List.mem_cons_self
    obtain ⟨r,lk,out⟩ := R.step_record hp (previous_of_cut eq)
    simp [starting,lk,out]

theorem walk_arc (R : Routing I h) (pre arc tail : List Point) (eq : I.visible = pre++arc++tail) :
    Walk h (encode R.loc pre.getLast?) (encode R.loc (pre++arc).getLast?) (arc.reverse.map R.loc) := by
  induction arc using List.reverseRecOn generalizing tail with
  | nil => simp [Walk.done]
  | append_singleton arc p ih =>
    have cut : I.visible = (pre++arc)++p::tail := by simpa [List.append_assoc] using eq
    have pv : p ∈ I.visible := cut ▸ List.mem_append_right _ List.mem_cons_self
    obtain ⟨r,lk,step⟩ := R.step_record pv (previous_of_cut cut)
    have less : .ptr (R.loc p) ≠ encode R.loc pre.getLast? := by
      cases pr : pre.getLast? with
      | none => simp [encode]
      | some q =>
        have qm := List.mem_of_getLast? pr
        have inQ : q ∈ pre++arc := List.mem_append_left _ qm
        have seen : q ∈ I.visible := cut ▸ List.mem_append_left _ inQ
        have order := upperChain_increasing I.points
        change I.visible.Pairwise _ at order
        rw [cut] at order
        have sep := (List.pairwise_append.mp order).2.2 q inQ p List.mem_cons_self
        intro ptr
        have dup : R.loc p = R.loc q := by simpa [encode] using ptr
        exact sep.ne (congrArg Prod.fst (R.injective (mem_upperChain.mp seen) (mem_upperChain.mp pv) dup.symm))
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,List.map_cons,
      ←List.append_assoc,List.getLast?_concat,encode,Option.map_some,Option.getD_some]
    apply Walk.take lk less
    rw [step]
    exact ih (p::tail) cut

end Routing

/-- A legal replacement plus its repaired source and bridge records is
sufficient to traverse and publish exactly the coordinate difference.
The two adjacent old union locators delimit the traversal. -/
theorem publish_replacement {I : Inputs} {d : Bool} {p : Point} {L pre tail : List Point}
    (legal : LegalReplace I d p L) (cut : I.visible = pre++p::tail)
    (absent : p ∉ (I.replace d p L).points) (m : Memory)
    (R : Routing (I.replace d p L) m.heap)
    (start : m.regs 0 = R.starting tail.head?) (limit : m.regs 1 = encode R.loc pre.getLast?)
    (outEmpty : m.regs 2 = .nil) (null : m.regs 3 = .nil) :
    let fresh := I.report (I.replace d p L)
    ∃ res : CallResult program.machine.State, program.evaluates (At 0 m) res ∧ res.output = fresh.map R.loc ∧
      res.time ≤ 9*fresh.length+1 ∧ res.peak ≤ m.heap.keys.card+fresh.length ∧ res.state.heap = m.heap := by
  let J := I.replace d p L
  let fresh := I.report J
  have partition : J.visible = pre++fresh++tail := JoinDelete.chain_splice absent legal.union_shrinks
    (fun a ha ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp ha)) ne) cut
  have w := R.walk_arc pre fresh tail partition
  rw [←R.start_correct partition,←start,←limit] at w
  obtain ⟨res,run,out,time,space,heap⟩ := publish_run w outEmpty null
  exact ⟨res,run,by simpa using out,by simpa using time,by simpa using space,heap⟩

end DCH.Merger.Publish
