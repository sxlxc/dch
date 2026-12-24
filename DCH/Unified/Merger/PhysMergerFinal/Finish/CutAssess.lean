module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ShortenBoth
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Carry
import Mathlib.Tactic

/-! Decide which cut needs a full retirement. For a longer cut, snapshot
the new point and all target addresses before the renewal preparation. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Start
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value : Word}

namespace Shorten
open Set DisjointCoreCreate.Bridge SpineCore.Init.Ends
variable {x : Data} {c : Cut} {l r v : Loc} {τ : Params} {A B : Inputs}

open TieBookWrapper (Row)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete
variable {g : Heap} {m : Tip.Scratch} {u' : Loc}

open Probe (TableWidth TableMem)
open Tip (Register Scratch)


def capture (east : Bool) : Step 8 10 :=
  .seq (fetch east) (.seq (.copy 5 2) (.clear 5))

def measure (east : Bool) : Step 8 10 :=
  .seq (reach east 1) (.seq (reach (!east) 2) (.ifEq 1 2 .skip (capture east)))

def assess (east : Bool) : Step 8 10 :=
  .seq init (.ifEq 0 4 .skip (measure east))

def assessBoth := Banks.join ((assess false).toRoutine 4) ((assess true).toRoutine 4) 4
def assessTime := (assess false).cost+1+(assess true).cost

def Snapshot (east : Bool) (c : Cut) (v : Loc) (a : Register) :=
  a 2 = .scalar v.point.pt.1 ∧ a 3 = .ptr v.cache ∧ a 4 = .ptr (tip east c).cache ∧
  a 6 = .scalar v.point.pt.2 ∧ a 7 = .scalar v.point.tag.code

theorem capture_exec (east : Bool) (pins : PinnedLane x m.heap b) (mc : c ∈ x.cuts b)
    (mv : v ∈ x.lane b) (ptr : m.reg 0 = .ptr c.addr) (key : m.reg 1 = .ptr v.addr) :
    ∃ z : Register, (capture east).exec m = some ⟨z,m.heap⟩ ∧ z 0 = .ptr c.addr ∧
      z 1 = .ptr v.addr ∧ z 5 = .nil ∧ Snapshot east c v z := by
  obtain ⟨_,_,_,_,_,row,lk,west,right,_⟩ := pins.pins _ _ mc
  obtain ⟨a,d,e⟩ := List.append_of_mem mv
  obtain ⟨q,rd,_,cache,_⟩ := pins.links _ _ _ e
  obtain ⟨_,at_,px,py,pt⟩ := pins.caches _ mv
  have src : row (definition east) = .ptr (tip east c).cache := by
    cases east
    · exact right
    exact west
  simp +decide [capture,fetch,Step.exec,Step.seqList,ptr,key,lk,src,rd,cache,at_,px,py,pt,
    Store.put,Snapshot]

structure Assessed (w : Work root I J K G u b flip p xs h f s out) (east : Bool)
    (a : Register) : Prop where
  seen : Tip.Matches w east (a 0)
  miss : a 0 = .nil → a 5 = .nil
  hit : ∀ i, a 0 = .ptr i → ∃ c l r v,
    c ∈ w.data.cuts b ∧ c.addr = i ∧ AtTip w east c ∧ Place w.data b east c l r v ∧
    a 1 = .ptr v.addr ∧ (a 1 ≠ a 2 ↔ Place.More w.data b c v) ∧
    (a 5 = if Place.More w.data b c v then .nil else .ptr i) ∧
    (Place.More w.data b c v → Snapshot east c v a)

variable {ls rs a : Register}

theorem assess_exec (old : Chords w.x b) (edit : PerturbedEdit I K b p xs J G flip)
    (sub : CertRefine.Seed.Contains w.ext g) (ans : Tip.Matches w east (a 5)) :
    ∃ u : Register, (assess east).exec ⟨a,g⟩ = some ⟨u,g⟩ ∧ Assessed w east u := by
  let n : Scratch := ((⟨a,g⟩ : Scratch).put 0 (a 5)).put 4 .nil
  have start : init.exec ⟨a,g⟩ = some n := rfl
  have e : n.reg 0 = a 5 := by rfl
  rcases ans.1 with miss | ⟨i,hit⟩
  · have no : n.reg 0 = n.reg 4 := e.trans miss
    refine ⟨n.reg,Step.exec_seq start (Step.exec_ifEq_true no (Step.exec_skip _)),?_,?_,?_⟩
    · rw [e];exact ans
    · exact fun _ => miss
    simp [e,miss]
  obtain ⟨c,mc,rfl,tip⟩ := current_tip w (east:=east) (hit ▸ ans)
  have ptr := e.trans hit
  have neq : n.reg 0 ≠ n.reg 4 := by rw [ptr]; change Word.ptr c.addr ≠ .nil; simp
  obtain ⟨l,r,v,u,row,pos,rd,path,opp,iff⟩ := ends w old edit (front_pinned w.post sub _) mc tip
  let k := n.put 1 (.ptr v.addr)
  let q := k.put 2 (.ptr u.addr)
  have one : (reach east 1).exec n = some k := reach_exec ptr rd path _
  have two : (reach (!east) 2).exec k = some q :=
    reach_exec (m:=k) (by simp +decide [k,Store.put,ptr]) rd opp _
  by_cases more : Place.More w.data b c v
  · have ne : q.reg 1 ≠ q.reg 2 := by
      change Word.ptr v.addr ≠ .ptr u.addr
      exact mt Word.ptr.inj (iff.mp more)
    obtain ⟨z,saved,hd,key,nil,snapshot⟩ := capture_exec (m:=q) east
      (front_pinned w.post sub _) mc pos.live ptr rfl
    refine ⟨z,Step.exec_seq start (Step.exec_ifEq_false neq
      (Step.exec_seq one (Step.exec_seq two (Step.exec_ifEq_false ne saved)))),
      by rw [hd,←hit];exact ans,fun _ => nil,?_⟩
    intro j eq
    obtain rfl := Word.ptr.inj (hd.symm.trans eq)
    exact ⟨_,_,_,_,mc,rfl,tip,pos,key,by simp [key,snapshot.1,more],
      nil.trans (ite_eq_left more).symm,fun _ => snapshot⟩
  have same : q.reg 1 = q.reg 2 := by
    change Word.ptr v.addr = .ptr u.addr
    exact congrArg Word.ptr (not_ne_iff.mp (mt iff.mpr more))
  refine ⟨q.reg,Step.exec_seq start (Step.exec_ifEq_false neq
    (Step.exec_seq one (Step.exec_seq two (Step.exec_ifEq_true same (Step.exec_skip _))))),
    show Tip.Matches w east (a 5) from ans,?_,?_⟩
  · exact fun e => (show a 5 = .nil from e)
  intro j eq
  obtain rfl := Word.ptr.inj (hit.symm.trans eq)
  exact ⟨_,_,_,_,mc,rfl,tip,pos,rfl,by simp [same,more],hit.trans (ite_eq_right more).symm,
    fun h => (more h).elim⟩

theorem assessBoth_runs (old : Chords w.x b) (edit : PerturbedEdit I K b p xs J G flip)
    (sub : CertRefine.Seed.Contains w.ext g) (seen : Tip.Seen w ls rs) :
    ∃ low high : Register,
      assessBoth.Runs (Banks.store ls rs g) (Banks.store low high g) assessTime g.keys.card ∧
      Assessed w false low ∧ Assessed w true high ∧ low 0 = ls 5 ∧ high 0 = rs 5 := by
  obtain ⟨low,left,lo⟩ := assess_exec (a:=ls) old edit sub (seen false)
  obtain ⟨high,right,hi⟩ := assess_exec (a:=rs) old edit sub (seen true)
  have both := Banks.runs 4 (Step.sound _ 4 left).1 (Step.sound _ 4 right).1
  have same {p q : Word} {d : Bool} (h : Tip.Matches w d p) (k : Tip.Matches w d q) :
      p = q := by
    rcases h.1 with rfl | ⟨i,hit⟩
    · rcases k.1 with rfl|⟨i,e⟩
      · rfl
      have := (h.2 i).mpr ((k.2 i).mp e)
      contradiction
    exact hit.trans ((k.2 i).mpr ((h.2 i).mp hit)).symm
  exact ⟨_,_,both.mono le_rfl (max_le le_rfl le_rfl),lo,hi,same lo.seen (seen false),
    same hi.seen (seen true)⟩

end Shorten
end DCH.Unified.Merger.PhysMergerFinal.Finish
