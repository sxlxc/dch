module

public import DCH.Hull.ChartGroupNativePublications
import Mathlib.Tactic

/-! Charge every retired vertex and each block header to the stream cost already present in the primary insertion. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical


open Slot.Primary (Root Present)
open Merger.Physical (Extends)
open JoinDelete.Physical.JoinFork (twoLevels)
open Outer (Block)
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J L : Rows 9} {a b i : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {x y root : Cell} {xs ys zs : List Cell} {l r out : Block rep} {bs : List (Block rep)}

variable {m k : Rows 6} {e : RecordFields.Extra 3}
  {s : Group.Mem} {p : Slot.Payload}

open Kinetic.Tournament
variable {h j : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}

open Arena (front)
variable {js : List ℕ} {events : List (Outer.Birth rep)} {stop_ history : Word}

open Merger.Physical (Cell Chain head)
open Outer
variable {ps qs acc : List Point} {pt : Point} {s t u : Registers} {w' : Word}

variable {cs : List Change} {c : Change} {after_ : Word}

open ChainTree

theorem leaves_le {α} : ∀ {h} (t : ChainTree.Tree α h), (items t).length ≤ records t := by
  intro h
  induction h with
  | zero => intro t; exact le_rfl
  | succ h ih =>
    rintro ⟨c,_,_,rfl,rfl⟩
    cases c with
    | two a b =>
      have := ih a
      have := ih b
      change (contents ([a,b] : List (ChainTree.Tree α h))).length ≤ records a + (records b + 0) + 1
      simp only [contents,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append]
      change (items a).length+(items b).length ≤ _
      omega
    | three a b c =>
      have := ih a
      have := ih b
      have := ih c
      change (contents ([a,b,c] : List (ChainTree.Tree α h))).length ≤
        records a + (records b+(records c+0))+1
      simp only [contents,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append]
      change (items a).length+((items b).length+(items c).length) ≤ _
      omega

theorem stream_work (l : Block rep) :
    (envelopeStream l).ret.length+1≤(envelopeStream l).time := by
  unfold envelopeStream
  split
  · exact le_rfl
  · rename_i t _
    have := leaves_le t.tree
    simp only [emit_eq,List.append_nil,List.length_reverse,List.length_map]
    omega

theorem streams_work (bs : List (Block rep)) :
    (streams bs).ret.flatten.length+bs.length+1≤(streams bs).time := by
  induction bs with
  | nil => exact le_rfl
  | cons x xs ih =>
    have := stream_work x
    simp only [streams,List.flatten_cons,List.length_append,List.length_cons]
    omega

theorem journal_work (hs : Merger.Spec op rep φ C) (g lev : ℕ) (c : Cache (Block rep) h)
    (x : Block rep) (rs : Buckets (Route h)) :
    let z := (readJournal hs g lev c x rs).result
    (z.steps.map bill).sum ≤ z.work := by
  induction rs generalizing lev x with
  | nil => exact Nat.zero_le _
  | cons b bs ih =>
    by_cases small : b.length+1<g
    · simp only [readJournal,ite_eq_left small,List.map_nil,List.sum_nil];exact Nat.zero_le _
    let src := x::b.map c.get
    let jn := group (BlockState.primary hs) src
    have cost := streams_work src
    have tail := ih (lev+1) jn.ret
    dsimp only at tail
    simp only [readJournal,ite_eq_right small,List.map_cons,List.sum_cons,bill]
    dsimp only [jn,src] at tail cost
    omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
