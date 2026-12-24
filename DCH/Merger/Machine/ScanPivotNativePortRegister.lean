module

public import DCH.Merger.Machine.ScanPivotNativePortMap
import Mathlib.Tactic

/-! Initialize the base-to-handle table, then translate each reported name by reading its issued record, source base and compact field. Write the reverse link on the same visit. -/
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

namespace Zig.Port
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

open PaperReplace PaperReplace.Direct
open Cslib.Algorithms.Lean
variable {c : Specialized.Setting} {v₀ : Labelled.Manager c.inner}
  {out : CallResult (Labelled.Manager c.inner)} {name : Point → ℕ} {book : LocatorTable}
local notation "src_" => (c.outer.pad I)
local notation "dst_" => (c.outer.pad (I.replace d p L))
local notation "code_" => (c.code.paint ∅ (c.outer.pad I))
local notation "code'_" => (c.code.paint ∅ (c.outer.pad (I.replace d p L)))
local notation "freshName_" => (Tie.Book.extend v₀.book.next name (I.report (I.replace d p L)))

def attach (c : Specialized.Setting) (v₀ : Labelled.Manager c.inner) (w : Memory)
    (left right : List Point) : TimeM ℕ Pointers := do
  let a ← paperSource c v₀ false left
  let b ← host w.heap (w.regs 9) .nil false left
  let x ← bind (fun _ => 0) a b
  let u ← paperSource c v₀ true right
  let v ← host w.heap (w.regs 9) .nil true right
  bind x u v

theorem attach_spec (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (st : Staged w I dir l r A B loc seen) (dis : exclusive I) :
    Map c v₀ I loc (attach c v₀ w I.left I.right).ret ∧
    (attach c v₀ w I.left I.right).time=38*(I.left.length+I.right.length)+70 := by
  have pl := paper_source state false
  have pr := paper_source state true
  have cl := created st false
  have cr := created st true
  simp only [Inputs.side,Bool.false_eq_true,↓reduceIte] at pl pr cl cr
  let x := (bind (fun _ => 0) (I.left.map (source c v₀ false)) (I.left.map loc)).ret
  have l_ := bind_spec (fun _ => 0) (source c v₀ false) loc I.left
  have r_ := bind_spec x (source c v₀ true) loc I.right
  simp only [attach,TimeM.ret_bind,TimeM.time_bind,pl.1,pl.2,pr.1,pr.2,cl.1,cl.2,cr.1,cr.2,l_.1]
  dsimp only [x] at r_
  rw [r_.1]
  refine ⟨?_,by omega⟩
  intro d q hq
  cases d
  · rw [r_.2.2]
    · exact l_.2.1 _ hq (fun _ m => state.equal fits hq m)
    intro used
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp used
    exact Finset.disjoint_left.mp dis (List.mem_toFinset.mpr hq)
      (List.mem_toFinset.mpr (state.equal fits (d:=true) (g:=false) hp hq eq ▸ hp))
  · exact r_.2.1 _ hq (fun _ m => state.equal fits hq m)

variable {links back : Pointers} {ids_ : List ℕ}

def readHandles (v₀ : Labelled.Manager c.inner) (links : Pointers) :
    List ℕ → TimeM ℕ (List ℕ)
  | [] => do TimeM.tick 2; pure []
  | id::ids => do
    TimeM.tick 16
    let tail ← readHandles v₀ links ids
    pure (links (fetch v₀ id)::tail)

theorem read_spec (state : Tagged c v₀ I name) (fits : I.points⊆c.domain) (ok : I.Legal)
    (dis : exclusive I) (map : Map c v₀ I loc links) (public_ : arc⊆I.visible) :
    (readHandles v₀ links (arc.map name)).ret=arc.map loc ∧
    (readHandles v₀ links (arc.map name)).time=16*arc.length+2 := by
  induction arc with
  | nil => exact ⟨rfl,rfl⟩
  | cons q arc ih =>
    have shown := public_ List.mem_cons_self
    obtain ⟨d,own⟩ := Tie.side_cases (upperVertices_subset _ (mem_upperChain.mp shown))
    obtain ⟨tail,bill⟩ := ih (fun _ h => public_ (.tail _ h))
    have read := (congrArg links (state.fetch fits ok dis shown own)).trans (map _ _ own)
    simp only [List.map_cons,readHandles,TimeM.ret_bind,TimeM.time_bind,TimeM.ret_pure,TimeM.time_pure,
      TimeM.time_tick,tail,bill,List.length_cons,read]
    exact ⟨trivial,by omega⟩

def reverse_ (v₀ : Labelled.Manager c.inner) (links back : Pointers)
    (ids_ : List ℕ) : TimeM ℕ (List ℕ × Pointers) := do
  let handles ← readHandles v₀ links ids_
  let back' ← bind back handles ids_
  pure (handles,back')

theorem reverse_spec (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (st : Staged w I dir l r A B loc seen) (dis : exclusive I)
    (map : Map c v₀ I loc links) (back : Pointers) (public_ : arc⊆I.visible)
    (ids : ids_=arc.map name) (old : ∀q∈I.visible,q∉arc → back (loc q)=name q) :
    let a := reverse_ v₀ links back ids_
    a.ret.1=arc.map loc ∧ (∀q∈I.visible,a.ret.2 (loc q)=name q) ∧ a.time=26*arc.length+4 := by
  have read := read_spec state fits st.legal dis map public_
  have bind_ := bind_spec back loc name arc
  simp only [reverse_,ids,TimeM.ret_bind,TimeM.time_bind,TimeM.ret_pure,TimeM.time_pure,
    read.1,read.2,bind_.1]
  refine ⟨trivial,?_,by omega⟩
  intro q hq
  have one (x : Point) (hx : x∈arc) := st.unique q (st.mem_visible hq) x (st.mem_visible (public_ hx))
  by_cases hit : q∈arc
  · exact bind_.2.1 _ hit one
  rw [bind_.2.2,old _ hq hit]
  intro used
  obtain ⟨x,m,eq⟩ := List.mem_map.mp used
  exact hit ((one _ m eq.symm).symm ▸ m)
end Zig.Port

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
