module

public import DCH.Merger.Machine.ScanPivotNativeZigProbe
import Mathlib.Tactic

/-! Every change to the heap in the search loop is an incoming-link write on an endpoint in the affected interval. Compose these writes without extracting, saving or rescanning the heap. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace Zig
open March
variable {x y z q : Point} {edge prior : Option Point} {P Q seen skipped : List Point} {t : Local}

structure Wired (h k : Storage) (J : Inputs) (loc : Point → ℕ) (R : List Point) : Prop where
  keys : k.keys=h.keys
  frame : ∀i f,f≠5 ∨ i∉R.map loc → FingerTree.Code.read k i f=FingerTree.Code.read h i f
  hit : ∀q∈R,Mark.Correct k J loc q

variable {R : List Point}

theorem Wired.staged (a : Wired w.heap k J loc R) (st : Staged w J dir l r A B loc seen) :
    Staged {w with heap:=k} J dir l r A B loc seen :=
  Crossing.retarget (m:={w with heap:=k}) st rfl (fun i f ne => a.frame i f (.inl ne))

theorem Wired.append (st : Staged w J dir l r A B loc seen)
    (cut : J.visible=left++arc++y::right) (a : Wired w.heap h J loc [y]) (b : Wired h k J loc arc) :
    Wired w.heap k J loc (arc++[y]) := by
  refine ⟨b.keys.trans a.keys,?_,?_⟩
  · intro i f safe
    have restrict (X : List Point) (sub : X⊆arc++[y]) : f≠5 ∨ i∉X.map loc :=
      safe.imp_right fun no m => no (List.map_subset _ sub m)
    exact (b.frame _ _ (restrict arc (fun _ m => List.mem_append_left _ m))).trans
      (a.frame _ _ (restrict [y] (fun _ m => List.mem_append_right _ m)))
  · intro z hz
    rcases List.mem_append.mp hz with first|last
    · exact b.hit z first
    obtain rfl := List.mem_singleton.mp last
    have off : loc z∉arc.map loc := by
      intro hit
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp hit
      exact Crossing.apart st cut hx List.mem_cons_self eq
    obtain ⟨val,read,geom⟩ := a.hit z (by simp)
    exact ⟨val,(b.frame _ _ (.inr off)).trans read,geom⟩

theorem Wired.empty (h : Storage) : Wired h h J loc [] :=
  ⟨rfl,fun _ _ _ => rfl,by simp⟩

structure Stayed (s t : Local) : Prop where
  nil_ : t.reg 0=s.reg 0
  base : t.reg 5=s.reg 5
  far_ : t.reg 9=s.reg 9

theorem stayed (f : Tangent.Frame s t) : Stayed s t :=
  ⟨f.preserved 0 (by decide),f.preserved 5 (by decide),f.preserved 9 (by decide)⟩

theorem Stayed.trans {u : Local} (a : Stayed s t) (b : Stayed t u) : Stayed s u :=
  ⟨b.nil_.trans a.nil_,b.base.trans a.base,b.far_.trans a.far_⟩

theorem edge_exec {idx : Fin 10} (st : Staged w J dir l r A B loc seen)
    (heap : s.heap=w.heap) (cut : J.visible=left++q::y::right)
    (cur : s.reg 1=.ptr (loc y)) (arg : s.reg idx=Publish.encode loc (mixed J (some q) y)) :
    ∃k,((.atom (.write 1 5 idx) : Small)).exec s=some {s with heap:=k} ∧ Wired s.heap k J loc [y] := by
  have vis : y∈J.visible := cut ▸ List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have live : loc y∈s.heap.keys := heap ▸ Retained.read_live (st.refs _ (st.mem_visible vis)).2.2.1
  obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp live))
  let k := setField s.heap (loc y) 5 (s.reg idx)
  refine ⟨k,by simp [Script.exec,Atom.exec,cur,k,setField,lk],set_keys ..,?_,?_⟩
  · intro j f safe
    have outside : ¬(j=loc y ∧ f=5) := by rintro ⟨rfl,rfl⟩;simp at safe
    simp [k,set_read live,outside]
  · intro z hz
    obtain rfl := List.mem_singleton.mp hz
    have pos : J.visible=(left++[q])++z::right := by simpa using cut
    apply Mark.correct_cut pos
    simp [k,set_read live,arg]

theorem exchange_word (dis : exclusive J) (own : y∈J.side (!d)) (opp : x∈J.side d) :
    mixed J (some x) y=some x := by
  apply (mixed_iff J _ _ x).mpr
  rw [Tangent.same_side dis own]
  exact ⟨rfl,fun m => distinct dis opp m rfl⟩

theorem advance_word (dis : exclusive J) (own : y∈J.side d) (other : q∈J.side d) :
    mixed J (some q) y=none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro z hz
  obtain ⟨eq,missing⟩ := (mixed_iff J _ _ z).mp hz
  rw [Tangent.same_side dis own] at missing
  exact missing (Option.some.inj eq ▸ other)

end Zig

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
