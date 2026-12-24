module
public import DCH.Unified.Merger.PhysMergerFinal.Trim.Stationary
import Mathlib.Tactic

/-! Read the live mode of an unowned stamped splitter and reclaim its entire tree. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Retire
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SplitterFast (fastSplitter)


def treeArgs (sd : Bool) : Step R_tp 10 := .seqList [
  .read (high 0) 4 (port 0),.read (high 0) 0 (port 24),.read (high 0) 1 (port 25),
  .read (high 0) 6 (port 1),.const (Candidate.closedCode sd) (port 2)]

def tree (sd : Bool) : Machine :=
  .seq (port 27) ((treeArgs sd).toRoutine (port 27))
    (ifEq (port 1) (port 2) (embed fastSplitter.reclaim) (embed fastSplitter.reclaimOpen))

def treeRate := fastSplitter.C * (1 + fastSplitter.C) + 60

private theorem closed_bill {C n d : ℕ} (h : d ≤ C * (1+n)) :
    9 + 1 + (C * (1+d) + 1) ≤ (C*(1+C)+60) * (1+n) := by
  have le : C * (1+d) ≤ C * ((1+C)*(1+n)) :=
    Nat.mul_le_mul_left _ (by rw [Nat.add_mul,one_mul];omega)
  rw [← Nat.mul_assoc] at le
  rw [Nat.add_mul _ 60]
  omega

private theorem open_card {r p q : Word} {es : CertRefine.SplitterIO.Entries} {n : ℕ} {h : Heap}
    (model : FingerTree24SplitJoin.Rep r p q es n h) :
    h.keys.card ≤ 2 * es.length := by
  obtain ⟨ys,m,rfl,_,_⟩ := model.unpack
  rw [FingerTree24SplitJoin.entries,List.length_map]
  rcases m with ⟨_,_,_,rfl⟩ | ⟨_,_,hm⟩
  · simp
  exact hm.card_le

variable {x : Data} {sd : Bool} {s : State} {z : SiteData} {l r : Word}

theorem tree_runs (cur : bankRegs s 0 = .ptr z.addr)
    (src : StampedPayload x sd s.heap z l r) :
    ∃ t, (tree sd).Runs s t (treeRate * (1+z.inner.length)) s.size ∧
      Split s.heap z.storage t.heap ∧ saved t = saved s := by
  obtain ⟨f,sp,_⟩ := DisjointCoreFront.separate src.storage
  obtain ⟨p,q,w,rd,repr⟩ := src.header
  let u := ((((s.put (port 0) z.handle).put (port 24) p).put (port 25) q).put
    (port 1) z.flags).put (port 2) (.scalar (Candidate.closedCode sd))
  have start : ((treeArgs sd).toRoutine (port 27)).Runs s u 9 s.size := by
    have arg : s.reg (slot (laneReg 0)) = .ptr z.addr := cur
    exact (Step.sound _ _ (by
      simp [treeArgs,Step.seqList,Step.exec,Store.put,u,high,apart,arg,rd,siteRow] )).1
  have bank : saved u = saved s := by
    funext i
    simp [Fusion.reg_saved,u,Store.put,apart]
  have handle : (low u).reg 0 = z.handle := by
    simp (disch := apply Fusion.ports;decide) [Fusion.reg_low,u,Store.put]
  have flag : u.reg (port 1) = u.reg (port 2) ↔ z.closed = true := by
    simp (disch := apply Fusion.ports;decide) [u,Store.put]
    cases mode : z.closed
    · have open_ : z.flags = .scalar (Candidate.openCode sd) := by
        rw [SiteData.flags,mode]
        exact congrArg Prod.snd src.flags
      rw [open_]
      cases sd <;> norm_num [Candidate.openCode,Candidate.closedCode,Bool.toNat]
    exact iff_of_true (by rw [SiteData.flags,mode];exact congrArg Prod.fst src.flags) rfl
  have len : z.entries.length = z.inner.length := by
    simp [SiteData.entries,src.length]
  by_cases mode : z.closed = true
  · obtain ⟨c,rep⟩ := src.closed mode
    rw [← handle] at rep
    have bound := fastSplitter.space rep
    rw [len] at bound
    obtain ⟨v,run,out⟩ := fastSplitter.reclaim_runs (low u) rep sp.eq sp.sep
    obtain ⟨t,go,eq,keep⟩ := embed_runs run
    have hp : t.heap = f := (congrArg Store.heap eq).trans out
    exact ⟨t,(Routine.seq_runs (port 27) start (ifEq_true (flag.mpr mode) go)).mono
      (closed_bill bound) (max_le le_rfl (max_le le_rfl le_rfl)),hp.symm ▸ sp,keep.trans bank⟩
  rw [Opening.Represents,ite_eq_right mode] at repr
  obtain ⟨n,rep,_⟩ := repr
  have left : (low u).reg 24 = p := by
    simp (disch := apply Fusion.ports;decide) [Fusion.reg_low,u,Store.put]
  have right : (low u).reg 25 = q := by
    simp (disch := apply Fusion.ports;decide) [Fusion.reg_low,u,Store.put]
  rw [← handle,← left,← right] at rep
  have bound := open_card rep
  rw [len] at bound
  obtain ⟨v,run,out⟩ := fastSplitter.reclaimOpen_fast_runs (s:=low u) rep sp.eq sp.sep
  obtain ⟨t,go,eq,keep⟩ := embed_runs run
  have hp : t.heap = f := (congrArg Store.heap eq).trans out
  refine ⟨t,(Routine.seq_runs (port 27) start (ifEq_false (mt flag.mp mode) go)).mono
    ?_ (max_le le_rfl (max_le le_rfl le_rfl)),hp.symm ▸ sp,keep.trans bank⟩
  rw [treeRate,Nat.add_mul _ 60]
  omega

end DCH.Unified.Merger.PhysMergerFinal.Start.Retire
