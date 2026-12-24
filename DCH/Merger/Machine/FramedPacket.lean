module

public import DCH.Merger.Machine.FramedCall
import Mathlib.Tactic

/-! Marshalling on a caller heap uses the actual fresh addresses and
preserves all permitted caller-base sharing in either source. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Framed
open PointerMachine HeapFrame
open scoped Classical

variable (P : Program) (frame : Rows P.machine.fields)

def move (frame : Rows F) (z : Point × ℕ) : Point × ℕ := (z.1,shift frame z.2)

theorem pair (x y : Word) : row (shift frame) (P.pair x y)=P.pair (word (shift frame) x) (word (shift frame) y) := by
  unfold Program.pair;rw [row_update,row_update];rfl

theorem allocate {s : P.machine.State} (x y : Word) :
    P.allocPair (placeState frame s) (word (shift frame) x) (word (shift frame) y)=
      (placeState frame (P.allocPair s x y).1,word (shift frame) (P.allocPair s x y).2) := by
  let f := shift frame
  have pr := embed_place frame s.heap
  have name : (placeState frame s).fresh=f s.fresh := pr.fresh.symm
  have away : f s.fresh∉frame.keys := fun h => fresh_not_mem (placeState frame s) (name ▸ pr.external h)
  have he := (pr.put s.fresh (P.pair x y) away).determined (embed_place frame _)
  rw [pair P frame] at he
  unfold Program.allocPair
  rw [name]
  exact congrArg (fun h : Rows P.machine.fields => ((⟨s.pc,row f s.reg,h⟩ : P.machine.State),Word.ptr (f s.fresh))) he

def packet (p : Packet P) : Packet P := ⟨placeState frame p.state,word (shift frame) p.head,p.bases.map (move frame)⟩

theorem marshal (s : P.machine.State) (reuse : Point→Option ℕ) (xs : List Point) :
    P.marshalUsing (placeState frame s) (fun p => (reuse p).map (shift frame)) xs=packet P frame (P.marshalUsing s reuse xs) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    let t := P.marshalUsing s reuse xs
    have translated := allocate P frame (s:=t.state) (.scalar p.1) (.scalar p.2)
    change P.allocPair (placeState frame t.state) (.scalar p.1) (.scalar p.2)=_ at translated
    have id : (placeState frame t.state).fresh=shift frame t.state.fresh := (embed_place frame t.state.heap).fresh.symm
    cases policy : reuse p with
    | none =>
      have next := allocate P frame (s:=(P.allocPair t.state (.scalar p.1) (.scalar p.2)).1) (.ptr t.state.fresh) t.head
      change P.allocPair (placeState frame (P.allocPair t.state (.scalar p.1) (.scalar p.2)).1) (.ptr (shift frame t.state.fresh)) (word (shift frame) t.head)=_ at next
      simp only [Program.marshalUsing,ih,policy,Option.map_none,packet,List.map_cons,move]
      change Packet.mk ((P.allocPair ((P.allocPair (placeState frame t.state) (.scalar p.1) (.scalar p.2)).1) (.ptr (placeState frame t.state).fresh) (word (shift frame) t.head)).1) _ _=_
      rw [id,translated,next]
    | some a =>
      have next := allocate P frame (s:=t.state) (.ptr a) t.head
      change P.allocPair (placeState frame t.state) (.ptr (shift frame a)) (word (shift frame) t.head)=_ at next
      simp only [Program.marshalUsing,ih,policy,Option.map_some,packet,List.map_cons,move]
      change Packet.mk ((P.allocPair (placeState frame t.state) (.ptr (shift frame a)) (word (shift frame) t.head)).1) _ _=_
      rw [next]

theorem start (s : P.machine.State) (label : Fin P.machine.labels) (x y : Word) :
    P.start (placeState frame s) label (word (shift frame) x) (word (shift frame) y)=placeState frame (P.start s label x y) := by
  unfold Program.start placeState atHeap;rw [row_update,row_update]

end DCH.Merger.Framed
