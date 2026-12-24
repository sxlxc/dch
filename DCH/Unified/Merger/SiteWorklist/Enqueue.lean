module

public import DCH.Unified.Merger.SiteWorklist.Loop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

namespace Packet
open Splitter (OpenTreeRep)
open FingerTree24Mut (K_del)

def setMode (closed : Bool) : Micro := if closed then .const 1 40 else .clear 40
def enqueue (p : Splitter.Code) (closed : Bool) : Code :=
  .seq 33 (p.bank 16) (.seq 33 ((setMode closed).toRoutine 33) (push.toRoutine 33))

def built (x : SiteRow) (t : Splitter.Mem) (es : Entries) (z : ℕ) (closed : Bool) : Site :=
  ⟨{ x with closed, splitterHandle := t.reg 0, first := t.reg 24, last := t.reg 25 },
    es,z,false,false⟩

variable {s : State} {a f base : Rows 10} {x : SiteRow} {todo : List Site}

theorem enqueue_runs {p : Splitter.Code} {u : Splitter.Mem} {k peak z : ℕ} {es : Entries} {b}
    (ctx : Context s x) (tail : WorklistRep base x.nextSite todo f)
    (go : p.Runs (low s) u k peak) (heap : u.heap = a ∪ f) (d : a.Disjoint f)
    (own : (built x u es z b).Owns a) :
    ∃ t, (enqueue p b).Runs s t (k+26) (peak+1) ∧
      WorklistRep base (t.reg 32) (built x u es z b::todo) t.heap ∧ t.reg 34 = s.reg 34 := by
  let v := u.extend (s.extra (R:=32) (K:=16))
  let y := v.put 40 (Splitter.bitWord b)
  have run : (p.bank 16).Runs s v k peak := by
    have h := Routine.bank_runs _ (s.extra (R:=32) (K:=16)) go
    unfold low at h
    rwa [Store.extend_base] at h
  have ev : (setMode b).exec v = some y := by cases b <;> rfl
  have mode : ((setMode b).toRoutine 33).Runs v y 1 v.size := by
    cases b <;> exact (Step.sound _ _ ev).1
  have ld : Loaded y (built x u es z b).cell :=
    ⟨ctx.next,ctx.left,ctx.right,ctx.head,ctx.tail,ctx.polarity,by simp [y,Store.put,built],
      rfl,rfl,rfl⟩
  obtain ⟨t,write,rep,keep⟩ := push_runs ld heap d own tail
  have := run.output_size
  have eq : y.size = v.size := rfl
  exact ⟨t,(Routine.seq_runs 33 run (Routine.seq_runs 33 mode write)).mono (by omega)
    (by omega),rep,keep 34 (by decide) (by decide)⟩

def coalesce := enqueue physSplitter.join true

theorem coalesce_runs {a b g : Rows 10} {p q} {xs ys : Entries} {mid : List Item}
    (ctx : Context s x) (tail : WorklistRep base x.nextSite todo f)
    (l : Rep (s.reg 0) (s.reg 24) (s.reg 25) xs p a)
    (r : Rep (s.reg 7) (s.reg 8) (s.reg 9) ys q b)
    (nx : s.reg 26 = .scalar xs.length) (ny : s.reg 10 = .scalar ys.length)
    (pkt : Splitter.Packet f mid g) (ptr : s.reg 31 = firstPtr mid)
    (heap : s.heap = a ∪ b ∪ g) (dis : a.Disjoint b) (sep : (a ∪ b).Disjoint g)
    (sorted : ((xs ++ values mid ++ ys).map Prod.fst).Pairwise (· < ·)) :
    ∃ t u z work,
      coalesce.Runs s t work (f.keys.card+physSplitter.C*(1+xs.length+mid.length+ys.length)+1) ∧
      WorklistRep base (t.reg 32) (built x u (xs++values mid++ys) z true::todo) t.heap ∧
      t.reg 34 = s.reg 34 ∧
      (∀ c, (joined xs (values mid) ys).Shrinks c →
        ∃ h, Compatible (built x u (xs++values mid++ys) z true) h c) ∧
      work+z ≤ physSplitter.scale*(p+q)+physSplitter.C*(1+mid.length)+26 := by
  obtain ⟨u,z,h,k,run,out,d,tree,paid⟩ := physSplitter.join_runs (low s) xs ys mid a b g f
    p q l r nx ny pkt ptr heap dis sep sorted
  obtain ⟨t,go,rep,keep⟩ := enqueue_runs (es:=xs++values mid++ys) (b:=true) (z:=z)
    ctx tail run out d ⟨_,tree⟩
  exact ⟨t,u,z,_,go,rep,keep,fun _ shrinks => ⟨h,_,tree,shrinks⟩,by omega⟩

end Packet

end DCH.Unified.Merger.SiteWorklist
