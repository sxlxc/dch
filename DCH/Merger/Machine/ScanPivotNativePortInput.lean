module

public import DCH.Merger.Machine.ScanPivotNativePortBundle
import Mathlib.Tactic

/-! Read the borrowed packet through its links and bases, then consult the back pointer at the compact handle. The manager's own entry check handles an unchanged singleton. -/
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
open Junction.Gaps
open Junction.Gaps.Books (ResidentState)
variable {c : Specialized.Setting} {v₀ : Labelled.Manager c.inner}
  {out : CallResult (Labelled.Manager c.inner)} {name : Point → ℕ} {book : LocatorTable}
  {ans : CallResult ResidentState}

  {bank : Store}


inductive ReadPacket (h : Storage) : Word → List Point → ℕ → Prop
  | nil : ReadPacket h .nil [] 2
  | cons {i j : ℕ} {x y : ℝ} {next : Word} {rest : List Point} {k : ℕ}
      (base : FingerTree.Code.read h i 0=some (.ptr j))
      (first : FingerTree.Code.read h j 0=some (.scalar x))
      (second : FingerTree.Code.read h j 1=some (.scalar y))
      (link : FingerTree.Code.read h i 1=some next)
      (tail : ReadPacket h next rest k) : ReadPacket h (.ptr i) ((x,y)::rest) (18+k)

theorem read_packet {w : Word} (p : Packet D h L w) : ReadPacket h w L (18*L.length+2) := by
  obtain ⟨xs,rfl,chain,rfl,base⟩ := p.contents
  clear p base
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨row,found,zero,one,⟨base,lk,a,b⟩,tail⟩ := chain
    have cost : 18*(List.map Cell.point (x::xs)).length+2=18+(18*(List.map Cell.point xs).length+2) := by
      simp only [List.length_map,List.length_cons];omega
    rw [cost]
    exact .cons (j:=x.base) (next:=head xs) (by simp [FingerTree.Code.read,found,zero])
      (by simp [FingerTree.Code.read,lk,a]) (by simp [FingerTree.Code.read,lk,b])
      (by simp [FingerTree.Code.read,found,one]) (ih tail)

def Look (bank : Store) (slot : Word) (L : List Point) (id : ℕ) (keep : Bool) :=
  ∃j,slot=.ptr j ∧ ∀c,∀m : c∈bank.paper.base.support,
    (bank.fields c m).reverse j=id ∧
    let entry := Labelled.entry (bank.paper.base.view c m) id L
    entry.time=9 ∧ ∃q k,entry.ret=some (q,k,keep)

theorem lookup (prior : Good bank I start book) (legal : LegalReplace I d p L)
    (arg : s.reg 0=.ptr (start p)) :
    Look bank (s.reg 0) L (book.locate p) (decide (p∈L)) := by
  refine ⟨_,arg,?_⟩
  intro c m
  have old := prior.attached c m
  have ready := prior.ready
  have fits := (Symbolic.Rep.members ready c m).1
  obtain ⟨idx,loc,st,issued,same⟩ := old.tags
  have visible := Specialized.inside fits legal.exposed
  have first := issued.get p (Tie.Book.mem_scope.mpr visible)
  have eq : L.head?=some p ↔ p∈L := by
    constructor
    · exact List.mem_of_mem_head?
    · intro keep;rw [Solo.retain_one (Symbolic.Rep.legal ready) legal keep];rfl
  refine ⟨old.back p legal.exposed,Labelled.entry_time ..,p,loc.locate (c.code.top (c.outer.pad I) ∅ p),?_⟩
  simp only [same _ legal.exposed,Labelled.entry,TimeM.ret_bind,first,TimeM.ret_pure,eq,Function.comp_apply]
end Zig.Port

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
