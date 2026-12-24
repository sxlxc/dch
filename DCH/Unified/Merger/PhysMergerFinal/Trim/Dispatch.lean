module
public import DCH.Unified.Merger.PhysMergerFinal.Trim.Decision
public import DCH.Unified.Merger.PhysMergerFinal.Trim.Stationary
import Mathlib.Tactic

/-! Test the far cache against the saved boundary before touching a
splitter. The no-op path works even for a closed or empty payload. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Trim
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open ColumnRay TwoPhaseEngine Fusion
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open scoped Classical

variable {s t u : State} {z y : SiteData} {l r w p q : Word} {v : Loc}
  {pre post vs : List Loc} {east back : Bool} {f : Heap} {x : Data} {sd : Bool}
  {xs ys : List SiteData}

def inspect (east : Bool) : Step R_tp 10 := .seqList [
  .copy (high 0) (port 0), .read (port 0) (if east then 2 else 3) (port 1),
  .read (port 1) 1 (port 1)]

def dispatch (east : Bool) : Machine :=
  .seq (port 27) ((inspect east).toRoutine (port 27))
    (ifEq (high 7) (port 1) (.skip _ _) (program (!east)))

theorem inspect_runs (east : Bool) (cur : bankRegs s 0 = .ptr z.addr)
    (work : Worklist s.heap (xs ++ z::ys)) :
    ∃ u, ((inspect east).toRoutine (port 27)).Runs s u 5 s.size ∧
      u.heap = s.heap ∧ saved u = saved s ∧ u.reg (port 0) = .ptr z.addr ∧
      u.reg (port 1) = .ptr (bound z east).vertex.cache := by
  have here : Worklist s.heap (z::ys) := by
    induction xs with
    | nil => exact work
    | cons _ _ ih => exact ih work.2
  obtain ⟨⟨_,_,_,_,_,_,site,low,hi⟩,_⟩ := here
  let u := (s.put (port 0) (.ptr z.addr)).put (port 1) (.ptr (bound z east).vertex.cache)
  change s.reg (slot (laneReg 0)) = _ at cur
  refine ⟨u,(Step.sound _ _ ?_).1,rfl,?_,?_,?_⟩
  · cases east <;> simp (disch := first | apply ports;decide | exact apart _ _)
      [u,inspect,Step.seqList,Step.exec,high,Store.put,cur,site,bound,siteRow] <;>
      simp [low,hi,boundRow]
  · funext i
    simp (disch := exact apart _ _) [u,reg_saved,Store.put]
  · simp (disch := apply Fusion.ports;decide) [u,Store.put]
  simp [u,Store.put]

def Change (s t : State) (z y : SiteData) (east : Bool) (l r : Word) :=
  (t.heap = s.heap ∧ y = z) ∨
  ∃ f w pre post, Split s.heap z.storage f ∧ z.addr ∈ f ∧
    Result s t z y (!east) pre post f l r w

theorem Result.preceded (out : Result u t z y back pre post f l r w)
    (safe : saved u = saved s) : Result s t z y back pre post f l r w :=
  {out with keptBank := fun j a b => (out.keptBank j a b).trans (congrFun safe j)}

theorem dispatch_runs (cur : bankRegs s 0 = .ptr z.addr)
    (choose : Choice z east s vs)
    (open_ : bankRegs s 7 ≠ .ptr (bound z east).vertex.cache → z.closed = false)
    (src : StampedPayload x sd s.heap z l r) (nd : (z.inner.map Loc.cache).Nodup)
    (work : Worklist s.heap (xs ++ z::ys))
    (distinct : ((xs ++ z::ys).flatMap SiteData.ids).Nodup)
    (live : ∀ i ∈ (xs ++ z::ys).flatMap SiteData.ids, i ∈ s.heap) :
    ∃ t k y, (dispatch east).Runs s t k s.size ∧ Hardware.Audited (dispatch east) s t k s.size ∧
      Keep s t ∧ t.reg (port 0) = .ptr z.addr ∧ y.inner = vs ∧ Change s t z y east l r ∧
      StampedPayload x sd t.heap y l r ∧ Worklist t.heap (xs ++ y::ys) ∧
      ((xs ++ y::ys).flatMap SiteData.ids).Nodup ∧
      k + coreOracleCost * (z.inner.length - y.inner.length) +
        archiveReserve (xs ++ y::ys) ≤ archiveReserve (xs ++ z::ys) + 7 := by
  obtain ⟨u,go,heap,safe,ptr,tag⟩ := inspect_runs east cur work
  have bank (i) : bankRegs u i = bankRegs s i := congrFun safe _
  have dec : u.reg (high 7) = u.reg (port 1) ↔
      bankRegs s 7 = .ptr (bound z east).vertex.cache := by
    change bankRegs u 7 = _ ↔ _
    rw [tag,bank]
  rcases choose with ⟨eq,rfl⟩|⟨ne,pre,v,post,cut,near,rfl⟩
  · have run : (dispatch east).Runs s u 7 s.size :=
      (Routine.seq_runs (port 27) go (ifEq_true (Q:=program (!east))
        (dec.mpr eq) (Routine.skip_runs u))).mono le_rfl
          (max_le le_rfl (max_le go.output_size go.output_size))
    exact ⟨u,7,z,run,Hardware.audited run,fun j _ _ => congrFun safe j,ptr,rfl,
      .inl ⟨heap,rfl⟩,heap.symm ▸ src,heap.symm ▸ work,distinct,by simp [Nat.add_comm]⟩
  obtain ⟨t,k,y,f,w,step,_,part,head,out,pay,work',unique,bill⟩ :=
    stationary_runs (!east) ((bank 0).trans cur) ((bank 6).trans near)
      (show StampedPayload x sd u.heap z l r by rw [heap];exact src)
      (open_ ne) cut nd (by rw [heap];exact work) distinct (by rw [heap];exact live)
  have run : (dispatch east).Runs s t (5+1+(k+1)) s.size :=
    (Routine.seq_runs (port 27) go (ifEq_false (P:=.skip _ _) (mt dec.mp ne) step)).mono
      le_rfl (max_le le_rfl (max_le go.output_size go.output_size))
  have res := out.preceded safe
  exact ⟨t,_,y,run,Hardware.audited run,res.keptBank,res.current,by rw [res.shape];rfl,
    .inr ⟨f,w,pre,post,heap ▸ part,head,res⟩,pay,work',unique,by omega⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Trim
