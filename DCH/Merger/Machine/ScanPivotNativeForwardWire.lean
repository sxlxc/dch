module

public import DCH.Merger.Machine.ScanPivotNativeForwardBlank
import Mathlib.Tactic

/-! The first edited-chain winner stores the predecessor handle directly. Nil candidates leave the bridge field untouched. -/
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

namespace Zig.Forward
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

variable {Z : List Point}

theorem Wired.extend (write : Zig.Wired w.heap h J loc [x])
    (st : Staged w J dir l r A B loc seen) (dis : exclusive J)
    (cut : J.visible=left++(W++x::Z)++right)
    (prior : ∀q∈left.getLast?,q∈J.side (!d)) (same : ∀q∈W,q∈J.side (!d))
    (other : ∀q∈x::Z,q∈J.side d) (blank : Blank w.heap loc (W++x::Z)) :
    Zig.Wired w.heap h J loc (W++x::Z) := by
  have keepW : Blank h loc W := by
    intro q hq
    have pos : J.visible=left++W++(x::Z++right) := by simp [cut]
    have ne : loc q≠loc x := fun e => Crossing.apart st pos hq (by simp) e
    exact (write.frame _ _ (.inr (by simp [ne]))).trans
      (blank _ (List.mem_append_left _ hq))
  have keepZ : Blank h loc Z := by
    intro q hq
    have pos : J.visible=(left++W)++[x]++(Z++right) := by simp [cut]
    have ne : loc x≠loc q := fun e => Crossing.apart st pos List.mem_cons_self
      (List.mem_append_left _ hq) e
    exact (write.frame _ _ (.inr (by simp [Ne.symm ne]))).trans
      (blank _ (List.mem_append_right _ (List.mem_cons_of_mem _ hq)))
  refine ⟨write.keys,?_,?_⟩
  · intro i f safe
    apply write.frame
    exact safe.imp_right (fun ne mem => ne (List.map_subset _
      (show [x]⊆W++x::Z from fun _ hx => List.mem_append_right _ (List.mem_singleton.mp hx ▸ List.mem_cons_self)) mem))
  · intro q hq
    rcases List.mem_append.mp hq with hw|rest
    · exact same_run dis (left:=left) (right:=x::Z++right) (by simp [cut]) prior same keepW _ hw
    rcases List.mem_cons.mp rest with rfl|hz
    · exact write.hit _ List.mem_cons_self
    · exact same_run dis (left:=(left++W)++[x]) (right:=right) (d:=d) (by simp [cut])
        (by simpa using other x List.mem_cons_self) (fun _ hz => other _ (List.mem_cons_of_mem _ hz)) keepZ _ hz

def settle : Small := .branch (.equal 1 0) .skip (.atom (.write 1 5 4))

theorem settle_exec (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (dis : exclusive J) (cut : J.visible=left++(W++Z)++right)
    (prior : left.getLast?=some b) (own : b∈J.side (!d)) (same : ∀q∈W,q∈J.side (!d))
    (other : ∀q∈Z,q∈J.side d) (blank : Blank w.heap loc (W++Z))
    (nil_ : s.reg 0=.nil) (cur : s.reg 1=Publish.encode loc Z.head?)
    (pick : Z≠[] → s.reg 4=Publish.encode loc (b::W).getLast?) :
    ∃h,settle.exec s=some {s with heap:=h} ∧ Zig.Wired w.heap h J loc (W++Z) := by
  have prev : ∀q∈left.getLast?,q∈J.side (!d) := fun _ hit =>
    Option.some.inj (prior.symm.trans hit) ▸ own
  cases Z with
  | nil =>
    rw [List.append_nil] at cut blank ⊢
    refine ⟨s.heap,by simp [settle,Script.exec,Comparison.target,cur,Publish.encode,nil_],
      congrArg _ heap,fun _ _ _ => by rw [heap],?_⟩
    exact heap ▸ same_run dis cut prev same blank
  | cons x Z =>
    obtain ⟨pre,q,eq⟩ : ∃pre q,left++W=pre++[q] := by
      have ne : left++W≠[] := List.ne_nil_of_mem (List.mem_append_left _ (List.mem_of_getLast? prior))
      obtain ⟨pre,eq⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast ne)
      exact ⟨_,_,eq⟩
    have last : (b::W).getLast?=some q := by
      have h : (left++W).getLast?=some q := by simp [eq]
      cases W with
      | nil => simpa [prior] using h
      | cons y ys => simpa using h
    have mem : q∈J.side (!d) := by
      rcases List.mem_cons.mp (List.mem_of_getLast? last) with rfl|h
      · exact own
      exact same _ h
    have act := pick (by simp)
    rw [last] at act
    have here : s.reg 1=.ptr (loc x) := cur
    have dir_ : J.visible=pre++q::x::(Z++right) := by
      rw [cut,←List.append_assoc left W,eq];simp
    have edge_ : mixed J (some q) x=some q :=
      exchange_word dis (by simpa using other x List.mem_cons_self) mem
    obtain ⟨h,ev,wired⟩ := edge_exec (idx:=4) st heap dir_ here (by rw [edge_];exact act)
    have cmp : (Comparison.equal 1 0).target s=some false := by simp [Comparison.target,here,nil_]
    refine ⟨h,by rw [settle,Script.exec,cmp];exact ev,?_⟩
    rw [heap] at wired
    exact Wired.extend wired st dis cut prev same other blank

end Zig.Forward

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
