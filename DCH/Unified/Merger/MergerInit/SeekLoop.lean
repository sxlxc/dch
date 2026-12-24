module

public import DCH.Unified.Merger.MergerInit.Seek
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

open Machine Ray

variable {base : Rows 10} {b : Ports} {check : Code} {test : TaggedPoint → Bool} {s u : Mem}

theorem Check.more (a : Check b test check s) (h : Saved b s u) : Check b test check u :=
  fun v e r => a v (e.trans h.heap) (fun i m => (r i m).trans (h.low i m))

theorem move_runs {p : TaggedPoint} {xs ys : List TaggedPoint}
    (inc : HeapSub base s.heap) (cfg : At base b s ⟨ys,p::xs⟩) :
    ∃ u, Run (lift ((move b).toRoutine 15)) s u 5 s.size ∧ Saved b s u ∧
      At base b u ⟨p::ys,xs⟩ ∧ u.reg 13 = u.reg b.cur := by
  obtain ⟨i,r,head,lk,pt,tail⟩ := cfg.cur.peek
  let v := ((s.put b.prev (.ptr i)).put b.cur (r 4)).put 13 (r 4)
  have n := b.next
  have hi : b.prev.val ≤ 7 := b.hi
  have a : b.cur ≠ b.prev := by simp [Fin.ext_iff];omega
  have z : b.prev ≠ 13 := by simp [Fin.ext_iff];omega
  have w : b.cur ≠ 13 := by simp [Fin.ext_iff];omega
  have ev : (move b).exec s = some v := by simp [move,Step.seqList,Step.exec,head,inc _ _ lk,v,Store.put,a]
  refine ⟨v,bank (Step.sound _ _ ev).1,⟨rfl,?_⟩,⟨?_,?_⟩,?_⟩
  · intro j l m _ k;simp [v,Store.put,l,m,k]
  · simpa [v,Store.put,z,a.symm,Maybe,← head] using pt
  · simpa [v,Store.put,w] using tail
  simp [v,Store.put,w]

def unitCost := checkCost+10

theorem loop_runs (a : Check b test check s) (ctx : Context s) (xs ys : List TaggedPoint)
    (inc : HeapSub base s.heap) (cfg : At base b s ⟨ys,xs⟩) (flag : s.reg 13 = s.reg b.cur) :
    let c := seek test ⟨ys,xs⟩
    ∃ t, Run (loop 13 15 (tick b check)) s t
      (unitCost*(xs.length-c.front.length+1)) s.size ∧ Saved b s t ∧ At base b t c := by
  induction xs generalizing ys s with
  | nil =>
    have zero : s.reg b.cur = .nil := cfg.cur.head
    refine ⟨s,(done (p:=tick b check) ((flag.trans zero).trans ctx.nil.symm)).mono ?_ le_rfl,
      ⟨rfl,fun _ _ _ _ _ => rfl⟩,?_⟩
    · simp [unitCost]
    simpa [seek,MarkerGap.readWhile] using cfg
  | cons x xs ih =>
    obtain ⟨_,_,head,_,pt,_⟩ := cfg.cur.peek
    have ne : s.reg 13 ≠ s.reg 15 := by simp [flag,head,ctx.nil]
    obtain ⟨v,go,fixed,h⟩ := a s rfl (fun _ _ => rfl) ctx x (pt.mono inc)
    have save := fixed.saved b
    have sz : v.size = s.size := congrArg (fun h : Rows 10 => h.keys.card) fixed.heap
    cases e : test x with
    | false =>
      let u := v.put 13 .nil
      have one : Run (tick b check) s u (checkCost+1+(1+1)) (max s.size (max v.size v.size)) := by
        rw [e] at h
        exact go.then (cond h (bank (rClear_runs v 13)))
      have f : Fixed v u := ⟨rfl,by intro i _ n;simp [u,Store.put,n]⟩
      have last := save.trans (f.saved b)
      have eq : u.reg 13 = u.reg 15 := by rw [(last.ctx ctx).nil];simp [u,Store.put]
      have endsize : u.size = v.size := rfl
      refine ⟨u,(more ne one (done eq)).mono ?_ (by omega),last,?_⟩
      · simp [seek,MarkerGap.readWhile,e,unitCost]
      simpa [seek,MarkerGap.readWhile,e] using f.atPort (fixed.atPort cfg)
    | true =>
      obtain ⟨u,run,keep,next,flag'⟩ := move_runs (by rw [fixed.heap];exact inc) (fixed.atPort cfg)
      have one : Run (tick b check) s u (checkCost+1+(5+1)) (max s.size (max v.size v.size)) := by
        rw [e] at h
        exact go.then (cond h run)
      have last := save.trans keep
      obtain ⟨t,tail,rest,z⟩ := ih (a.more last) (last.ctx ctx) (x::ys) (by rw [last.heap];exact inc) next flag'
      have size := run.size
      refine ⟨t,(more ne one tail).mono ?_ (by omega),last.trans rest,?_⟩
      · have l := (MarkerGap.readWhile_cost test xs).1
        simp only [seek,MarkerGap.readWhile,e,↓reduceIte,List.length_cons]
        rw [show xs.length+1-(MarkerGap.readWhile test xs).rest.length+1 =
          (xs.length-(MarkerGap.readWhile test xs).rest.length+1)+1 by omega]
        simp only [Nat.mul_add,Nat.mul_one]
        unfold unitCost;omega
      simpa [seek,MarkerGap.readWhile,e] using z

theorem scan_runs {c : Slider} (a : Check b test check s) (ctx : Context s) (inc : HeapSub base s.heap) (cfg : At base b s c) :
    let r := seek test c
    ∃ t, Run (scan b check) s t (unitCost*(c.front.length-r.front.length+1)+2) s.size ∧
      Saved b s t ∧ At base b t r := by
  rcases c with ⟨ys,xs⟩
  let u := s.put 13 (s.reg b.cur)
  have fixed : Fixed s u := ⟨rfl,by intro i _ n;simp [u,Store.put,n]⟩
  have k := fixed.saved b
  obtain ⟨t,run,save,out⟩ := loop_runs (a.more k) (k.ctx ctx) xs ys inc (fixed.atPort cfg)
    (by rw [fixed.reg b.cur (by have h := b.next;have l : b.prev.val ≤ 7 := b.hi;simp [Fin.ext_iff];omega)
      (by have h := b.next;have l : b.prev.val ≤ 7 := b.hi;simp [Fin.ext_iff];omega)];simp [u,Store.put])
  refine ⟨_,((bank (rCopy_runs s b.cur 13)).then run).mono ?_ (max_le le_rfl le_rfl),k.trans save,out⟩
  dsimp only;omega

end Sweep
end DCH.Unified.Merger.MergerInit
