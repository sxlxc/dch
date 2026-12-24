module

public import DCH.Merger.Machine.NativeABI
public import DCH.Merger.Machine.RetainedBases
import Mathlib.Tactic

/-! Public return from retained replacement, with a reusable two-source
state, the exact caller-base postcondition, and an empty report. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Retained
open PointerMachine FingerTree.Code SourceSplice Alignment Register Creation
open scoped Classical

abbrev routine (d : Bool) := standard (program d).code (program d).first

theorem splice_single (p : Point) (xs : List Point) : splice p [p] xs=xs := by
  induction xs with
  | nil => rfl
  | cons q xs ih => by_cases eq : q=p <;> simp [splice,eq,ih]

theorem unchanged (I : Inputs) (d : Bool) (p : Point) : I.replace d p [p]=I := by
  cases d <;> simp [Inputs.replace,Inputs.write,Inputs.side,splice_single]

theorem no_report (I : Inputs) : I.report I=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p hp
  obtain ⟨v,no⟩ := List.mem_filter.mp hp
  exact of_decide_eq_true no v

theorem returning {s m I dir l r A B es d old x} (ctx : Context s m I dir l r A B es d old x)
    (cover : Covered s.heap dir l r A B es) (root : m.regs 9=.ptr dir) (base : x.base∉[dir,l,r])
    (packet : ∀ i∈m.heap.keys, i∈s.heap.keys ∨ i=x.addr ∨ i=x.base) :
    ∃ res : CallResult (routine d).machine.State, (routine d).evaluates ⟨(program d).first,m.regs,m.heap⟩ res ∧
      ∃ loc bs, Native.Rep res.state I loc bs ∧ (basesOf A B).update bs I d old.point [(x.point,x.base)] ∧
        (∀ p∈I.visible,loc.locate p=locate es p) ∧
        (∀ p∈I.visible,∀ i, FingerTree.Code.read s.heap (locate es p) 0=some (.ptr i) →
          bs.owns I p i → FingerTree.Code.read res.state.heap (loc.locate p) 0=some (.ptr i)) ∧
        res.output=[] ∧ res.time≤37 ∧ res.peak≤m.heap.keys.card := by
  obtain ⟨b,n,c,hist,run_,pick,heap,current,_,zero,nine⟩ := ctx.execute
  let st : Done s m n I dir l r A B es d old x b c := ⟨ctx,hist,pick,heap,current⟩
  obtain ⟨fs,ready,ids⟩ := (st.indexed (nine.trans root) base).table
  have cover' := st.covered ready ids cover packet
  obtain ⟨res,call,mem,out,tm,peak⟩ := Native.empty_result run_ zero
  let loc : LocatorTable := ⟨locate fs,(routine d).read res.state⟩
  let bs := basesOf (A.map (change old x)) (B.map (change old x))
  have id {p : Point} (vis : p∈I.visible) : locate fs p=locate es p := by
    obtain ⟨t,hp⟩ := visible_owned I vis
    obtain ⟨z,hz,rfl⟩ := ready.find hp
    exact ids _ (List.mem_map_of_mem (f:=Cell.point) (side_in (d:=t) hz))
  have same : res.state.heap=n.heap := congrArg Memory.heap mem
  exact ⟨res,call,loc,bs,⟨dir,l,r,_,_,fs,mem.symm ▸ ready,same.symm ▸ cover',rfl,rfl⟩,
    st.bases ready,fun _ hp => id hp,fun p hp i was own => by
      change FingerTree.Code.read res.state.heap (locate fs p) 0=some (.ptr i)
      rw [same,id hp];exact st.preserves hp was own ready,out,tm,peak⟩

end DCH.Merger.Physical.SharedHandle.Retained
