module

public import DCH.Unified.Merger.MergerInit.Emit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Sweep

open Machine Ray Gaps

def other (d : Bool) : R := if d then 1 else 2
def fromReg (d : Bool) : R := if d then 1 else 0
def toReg (d : Bool) : R := if d then 0 else 2
def dst (d : Bool) : R := if d then 12 else 11
def port (d : Bool) := if d then right else left

def fire (d : Bool) := seq (branch (other d) 15 (lift ((single 0).toRoutine 15))
    (seq (scan (port d) (probeCode (port d) d (fromReg d) (toReg d)))
      (resolve (port d) (fromReg d) (toReg d)))) (lift (rCopy 9 (dst d)))

def shotCost (c r : Slider) := unitCost*(c.front.length-r.front.length+1)+25

structure Fired (d : Bool) (f h : Rows 10) (s : Mem) (ms : List Marker) (out : SymX × Slider)
    (g : Rows 10) (u : Mem) : Prop where
  data : Data f g u ms
  inc : HeapSub h g
  pos : At f (port d) u out.2
  val : column g (u.reg (dst d)) out.1
  reg : ∀ i : R, i ≠ (port d).prev → i ≠ (port d).cur → i ≠ 9 → i ≠ dst d →
    i ≠ 12 → i ≠ 13 → u.reg i = s.reg i

variable {s : Mem} {d : Bool} {p : TaggedPoint} {q : Option TaggedPoint} {f h : Rows 10}
    {ms : List Marker} {c : Slider}

theorem fire_runs (data : Data f h s ms) (cfg : At f (port d) s c)
    (pt : point f (s.reg 0) p) (nb : Maybe f (s.reg (other d)) q)
    (nonempty : c.all ≠ []) (ctx : Context s) :
    let out := shoot d p q c
    ∃ t g, Run (fire d) s t (shotCost c out.2) (s.size+1) ∧ Fired d f h s ms out g t := by
  let out := shoot d p q c
  let code := branch (other d) 15 (lift ((single 0).toRoutine 15))
    (seq (scan (port d) (probeCode (port d) d (fromReg d) (toReg d)))
      (resolve (port d) (fromReg d) (toReg d)))
  have aux : ∃ v u g, Run code s u (unitCost*(c.front.length-out.2.front.length+1)+23) (s.size+1) ∧
      Saved (port d) s v ∧ At f (port d) v out.2 ∧ Emitted f h v ms out.1 g u := by
    cases q with
    | none =>
      have eq : s.reg (other d) = .nil := nb
      obtain ⟨u,g,run,z⟩ := single_runs data pt (by decide)
      refine ⟨s,u,g,?_,⟨rfl,fun _ _ _ _ _ => rfl⟩,cfg,z⟩
      unfold code
      apply Run.mono (cond (b:=true) (by simp [ctx.nil,eq]) run) (by omega) (by omega)
    | some q =>
      let a := if d then q else p
      let b := if d then p else q
      have x : point f (s.reg (fromReg d)) a := by cases d;exact pt;exact nb
      have y : point f (s.reg (toReg d)) b := by cases d;exact nb;exact pt
      have o : point f (s.reg 0) (if d then b else a) := by cases d <;> exact pt
      have sub : HeapSub f s.heap := fun _ _ lk => data.inc _ _ (data.base _ _ lk)
      have i : fromReg d ≤ 2 := by cases d <;> decide
      have j : toReg d ≤ 2 := by cases d <;> decide
      have ck := probe_check (b:=port d) d _ _ i j (x.mono sub) (y.mono sub) (o.mono sub)
      obtain ⟨v,go,save,pos⟩ := scan_runs ck ctx sub cfg
      have r9 : v.reg 9 = s.reg 9 := save.reg _ (by cases d <;> decide)
        (by cases d <;> decide) (by decide) (by decide)
      have r10 : v.reg 10 = s.reg 10 := save.reg _ (by cases d <;> decide)
        (by cases d <;> decide) (by decide) (by decide)
      obtain ⟨u,g,run,z⟩ := resolve_runs (data.keep save.heap r9 r10) pos (save.ctx ctx).nil
        (i:=fromReg d) (j:=toReg d) (a:=a) (b:=b) (by rw [save.low _ i];exact x)
        (by rw [save.low _ j];exact y) (by cases d <;> decide) (by cases d <;> decide)
        (by rw [seek_all];exact nonempty)
      have ⟨_,ptr,_⟩ := (show point f (s.reg (other d)) q from nb)
      have sz := go.size
      refine ⟨v,u,g,?_,save,pos,z⟩
      unfold code
      apply Run.mono (cond (b:=false) (by simp [ptr,ctx.nil]) (go.then run)) _ (by omega)
      change unitCost*(c.front.length-out.2.front.length+1)+2+1+19+1 ≤ _
      omega
  obtain ⟨v,u,g,go,save,pos,z⟩ := aux
  let t := u.put (dst d) (u.reg 9)
  have size := go.size
  have same (i : R) (h9 : i ≠ 9) (hd : i ≠ dst d) (h13 : i ≠ 13) : t.reg i = v.reg i := by
    simp [t,Store.put,hd,z.same _ h9 h13]
  refine ⟨t,g,(go.then (bank (rCopy_runs u 9 (dst d)))).mono ?_ (max_le le_rfl size),?_,
    z.inc,?_,?_,?_⟩
  · change _ ≤ unitCost*(c.front.length-out.2.front.length+1)+25;omega
  · apply z.data.keep (u:=t) rfl <;> cases d <;> simp +decide [t,dst,Store.put]
  · constructor
    · rw [same _ (by cases d <;> decide) (by cases d <;> decide) (by cases d <;> decide)]
      exact pos.prev
    rw [same _ (by cases d <;> decide) (by cases d <;> decide) (by cases d <;> decide)]
    exact pos.cur
  · rw [show t.reg (dst d) = u.reg 9 by simp [t,Store.put]];exact z.col
  intro i a b k l m n
  exact (same _ k l n).trans (save.reg _ a b m n)

end Sweep
end DCH.Unified.Merger.MergerInit
