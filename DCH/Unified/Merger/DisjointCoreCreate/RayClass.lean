module
public import DCH.Unified.Merger.DisjointCoreCreate.RayBundle
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit.Retain
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open CertRefine PerturbCmp MergerBands SymbolicCreate
open FingerTree24Mut (Step)
open scoped Classical
open MergerInit.Machine MergerInit.Ray MergerBands.Gaps
open DCH.Unified.Merger.MergerInit.Sweep (At mid Maybe Context Chain prepare classify_runs shotCost)
structure Live (C : Caches) (base : Rows 10) (s : Mem) (f : Rows 10) (ms : List Marker) (prev : Option TaggedPoint)
    (xs : List TaggedPoint) (c l r : Slider) : Prop where
  data : ∃ h, Data C f h s ms
  src : Chain f (s.reg 0) xs
  prevPt : Maybe f (s.reg 1) prev
  middle : At f mid s c
  pair : Pair base s l r
  ctx : Context s

variable {C : Caches} {base f : Rows 10} {s : Mem} {p : TaggedPoint} {c : Slider} {ms : List Marker} {prev : Option TaggedPoint} {xs : List TaggedPoint} {l r : Slider}



theorem prepare_runs (a : Live C base s f ms prev (p::xs) c l r) :
    let z := advance p c
    ∃ u h, Run prepare s u (shotCost c z + predClock polyOrient + 3) s.size ∧
      Data C f h u ms ∧ point f (u.reg 0) p ∧ Maybe f (u.reg 1) prev ∧ Chain f (u.reg 2) xs ∧
      At f mid u z ∧ Pair base u l r ∧ Context u ∧ (u.reg 13 = u.reg 14 ↔ below p z) := by
  obtain ⟨h,data⟩ := a.data
  obtain ⟨i,v,ptr,lk,x,tail⟩ := a.src.peek
  have inc : HeapSub f s.heap := fun _ _ lk => data.inc _ _ (data.base _ _ lk)
  let t := s.put 2 (v 4)
  have pos : At f mid t c := by
    constructor
    · simpa +decide [mid,t,Store.put] using a.middle.prev
    simpa +decide [mid,t,Store.put] using a.middle.cur
  have ctx : Context t := by
    constructor <;> simp +decide [t,Store.put,a.ctx.nil,a.ctx.lt]
  obtain ⟨u,run,save,out,flag⟩ := classify_runs pos ctx inc (p:=p)
    (by simpa +decide [t,Store.put] using x)
  have reg (j : R) (m : j ∈ [0,1,5,6,7,8,9,10]) : u.reg j = s.reg j := by
    rw [save.reg _ (by revert j;decide) (by revert j;decide) (by revert j;decide) (by revert j;decide)]
    exact Function.update_of_ne (by revert j;decide : j ≠ 2) _ _
  refine ⟨_,h,((bank (rRead_runs s 0 4 2 ptr (inc _ _ lk))).then run).mono
    (by omega) (max_le le_rfl le_rfl),data.keep save.heap (reg _ (by decide)) (reg _ (by decide)),
    by rw [reg _ (by decide)];exact x,by rw [reg _ (by decide)];exact a.prevPt,
    by rw [save.low _ (by decide)];simpa [t,Store.put] using tail,out,⟨⟨?_,?_⟩,⟨?_,?_⟩,a.pair.x,a.pair.y⟩,
    save.ctx ctx,flag⟩
  · rw [reg _ (by decide)];exact a.pair.a.prev
  · rw [reg _ (by decide)];exact a.pair.a.cur
  · rw [reg _ (by decide)];exact a.pair.b.prev
  rw [reg _ (by decide)];exact a.pair.b.cur

end DCH.Unified.Merger.MergerInit.Retain
