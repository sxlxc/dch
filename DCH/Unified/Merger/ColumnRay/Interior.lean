module
public import DCH.Unified.Merger.ColumnRay.PaddedEngine
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

open DisjointCoreFront CertRefine SymbolicApply DisjointCoreCreate.Anchors
open DisjointCoreTwoPhase.Scan

/-- A caller with a real-only window and the raw bracket can use the
original split-and-shoot entry. Clear both sets of guard slots on return. -/
def clearGuards : Step R_tp 10 := .seqList [
  .clear (high 16),.clear (high 17),.clear (high 18),.clear (high 19),
  .clear (high 20),.clear (high 21),.clear (high 22),.clear (high 23)]
def splitAndShootPaddedInteriorRoutine : Program :=
  .seq (port 27) splitAndShootRoutine (clearGuards.toRoutine (port 27))

variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {x : Data} {f frame o : Rows} {sd : Bool} {τ : Params} {a b : Shot} {v : Window}
  {s : StoreCol} {phi : ℕ} {w : Loc}

theorem clearGuards_runs {q z : ℕ} (out : Output x sd τ f frame c a b v s q z)
    (inner : ∀ v' ∈ v.all, Inner v') (sort : (v.all.map key).Pairwise (· < ·)) :
    ∃ t, (clearGuards.toRoutine (port 27)).Runs s t 15 s.size ∧
      Exact.Output x sd τ f frame c a b v t q z := by
  let u := (((s.put (high 16) .nil).put (high 17) .nil).put (high 18) .nil).put (high 19) .nil
  let t := (((u.put (high 20) .nil).put (high 21) .nil).put (high 22) .nil).put (high 23) .nil
  have ex : clearGuards.exec s = some t := rfl
  obtain ⟨⟨l,r,mid,rest,hp,dl,df,pair,cm,ce,mem,sub⟩,lo,hi⟩ := out
  rw [Window.all,List.map_append,List.pairwise_append] at sort
  have left : Padding v.left [] v.left [] :=
    ⟨by simp,by simp,fun _ h => inner _ (List.mem_append_left _ h),by simp,by simp,by simp,sort.1⟩
  have right : Padding v.right [] v.right [] :=
    ⟨by simp,by simp,fun _ h => inner _ (List.mem_append_right _ h),by simp,by simp,by simp,sort.2.1⟩
  refine ⟨_,(Step.sound _ _ ex).1,⟨l,r,mid,rest,hp,dl,df,
    ⟨⟨blankSlots,_,left,?_,?_⟩,⟨blankSlots,_,right,?_,?_⟩⟩,cm,ce,mem,sub⟩,lo,hi⟩
  all_goals simp (disch := apply Fusion.slots_ne;decide) only [Slots.read,bankRegs,
    Fusion.reg_saved,high,t,u,Store.put,Function.update_self,Function.update_of_ne]
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · exact pair.left
  · exact ⟨rfl,rfl,rfl,rfl⟩
  exact pair.right

theorem splitAndShootPaddedInteriorRoutine_runs (base : Exact.Ready s v phi o frame)
    (inner : ∀ v' ∈ v.all, Inner v') (ptr : (low s).reg 28 = .ptr w.cache)
    (ca : Shadow.Cache frame w)
    (h : Brackets τ v w) (origin : w.eval τ = c.origin)
    (site : Site x sd τ f frame c a b v)
    (ha : bankRegs s 10 = .ptr a.site.addr) (hb : bankRegs s 11 = .ptr b.site.addr) :
    ∃ t q z splitWork rayWork,
      splitAndShootPaddedInteriorRoutine.Runs s t (splitWork + rayWork) (splitPeak v frame) ∧
      Exact.Output x sd τ f frame c a b v t q z ∧
      splitWork + reserve v.left.length q + reserve v.right.length z ≤
        reserve v.all.length phi + C_col_split + 16 ∧
      rayWork ≤ rayCost x sd τ c a b v ∧
      w.eval τ ∈ interior (clippedRegion (upperClosure T) G) ∧
      (charged τ c x sd true a v.left).Disjoint (charged τ c x sd false b v.right) := by
  obtain ⟨g,m,pad,_,rep⟩ := base.tree.model
  have l : g.left = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro u h
    have i := inner u (by rw [pad.parts];simp [h])
    have w := pad.west u h
    unfold Inner at i;norm_num [West,i] at w
  have r : g.right = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro u h
    have i := inner u (by rw [pad.parts];simp [h])
    have e := pad.east u h
    unfold Inner at i;norm_num [East,i] at e
  have eq : v.all = m := by simpa [l,r] using pad.parts
  have mem : v.candidate w ∈ v.all := by
    unfold Window.candidate;split <;> simp [Window.all,Window.left,Window.right]
  have input : Input (low s) v w phi o frame :=
    ⟨eq.symm ▸ rep,base.heap,base.sep,ptr,ca,base.loc _ mem⟩
  obtain ⟨u,q,z,k,i,go,out,bill,cost,inside,dis⟩ :=
    splitAndShootRoutine_runs input h origin site ha hb
  obtain ⟨t,clear,result⟩ := clearGuards_runs out inner (by rw [eq];exact pad.sorted)
  exact ⟨t,q,z,k+16,i,(Routine.seq_runs (port 27) go clear).mono (by omega)
    (max_le le_rfl go.output_size),result,by omega,cost,inside,dis⟩

end DCH.Unified.Merger.ColumnRay
