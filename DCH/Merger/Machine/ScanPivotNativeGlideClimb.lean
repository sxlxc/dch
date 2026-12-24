module

public import DCH.Merger.Machine.ScanPivotNativeGlideTurn
import Mathlib.Tactic

/-! The linked-list tangent traversal, counted by the increase in its supporting rank. -/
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

namespace Zig.Glide
open March Memo
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}

inductive Climb (J : Inputs) (g : Bool) (y : Point) : Point → List Point → ℕ → Prop
  | stop {x : Point} {P Q : List Point} (cut : J.side g=P++x::Q)
      (done_ : ∀b∈Q.head?,¬Scan.strictTurn x b y) :
      Climb J g y x (P++[x]) 0
  | step {x z : Point} {P Q R : List Point} {j : ℕ} (cut : J.side g=P++x::z::Q)
      (move : Scan.strictTurn x z y) (tail : Climb J g y z R j) :
      Climb J g y x R (j+1)

theorem climb (cut : J.side g=P++x::Q) :
    ∃R j,Climb J g y x R j := by
  induction Q generalizing P x with
  | nil => exact ⟨_,_,.stop cut (by simp)⟩
  | cons z Q ih =>
    by_cases move : Scan.strictTurn x z y
    · obtain ⟨_,_,tail⟩ := ih (P:=P++[x]) (x:=z) (by simp [cut])
      exact ⟨_,_,.step cut move tail⟩
    · exact ⟨_,_,.stop cut (by simpa using move)⟩

theorem Climb.support (path : Climb J g y x R j) (vis : y∈J.visible) (ok : J.Legal)
    (low : Lower (J.side g) y x) :
    Head J g y R ∧ j+prefixLen (J.side g) x=R.length-1 := by
  have ord := (BaseChain.of_canonical (ok.side_canonical g)).increasing
  induction path with
  | stop cut done_ =>
    exact ⟨halt vis low cut ok done_,by simp [before_eq cut ord]⟩
  | @step x z P Q R j cut move tail ih =>
    obtain ⟨cap,price⟩ := ih (forward vis low cut ok move)
    have next : J.side g=(P++[x])++z::Q := by simp [cut]
    rw [before_eq cut ord]
    rw [before_eq next ord,List.length_append,List.length_singleton] at price
    exact ⟨cap,by omega⟩

inductive Route (J : Inputs) (g : Bool) (y : Point) : Option Point → List Point → ℕ → Prop
  | empty : Route J g y none [] 0
  | wide {x : Point} (ge : y.1≤x.1) : Route J g y (some x) [] 0
  | climb {x : Point} {R : List Point} {j : ℕ}
      (lt : x.1<y.1) (path : Climb J g y x R j) : Route J g y (some x) R j

theorem route (seed : Start (J.side g) f p y) :
    ∃R j, Route J g y (cursor f p y (J.side g)) R j := by
  cases eq : cursor f p y (J.side g) with
  | none => exact ⟨_,_,.empty⟩
  | some x =>
    by_cases lt : x.1<y.1
    · have mem : x∈J.side g := by
        rcases seed.initial with ⟨e,_,_⟩ | ⟨_,e,l,_⟩
        · exact List.mem_of_mem_head? (e.symm.trans eq)
        · exact Option.some.inj (e.symm.trans eq) ▸ l.member
      obtain ⟨_,_,cut⟩ := List.append_of_mem mem
      obtain ⟨_,_,path⟩ := climb (y:=y) cut
      exact ⟨_,_,.climb lt path⟩
    · exact ⟨_,_,.wide (not_lt.mp lt)⟩

theorem Route.support (visit : Route J g y edge R j) (vis : y∈J.visible) (ok : J.Legal)
    (seed : Start (J.side g) f p y) (eq : cursor f p y (J.side g)=edge) :
    Head J g y R ∧ j+rank f p (J.side g)≤R.length-1 ∧ j+rank f y (J.side g)≤R.length-1 := by
  have ord := (BaseChain.of_canonical (ok.side_canonical g)).increasing
  have init := seed.initial
  rw [eq] at init
  cases visit with
  | empty =>
    rcases init with ⟨he,px,yx⟩ | ⟨_,e,_⟩
    · have none_ := List.head?_eq_none_iff.mp he.symm
      exact ⟨⟨⟨J.side g,by simp⟩,all_right (by simp [none_])⟩,by simp [rank,px],by simp [rank,yx]⟩
    · contradiction
  | @wide x ge =>
    rcases init with ⟨he,px,yx⟩ | ⟨z,e,l,_⟩
    · refine ⟨⟨⟨J.side g,by simp⟩,all_right ?_⟩,by simp [rank,px],by simp [rank,yx]⟩
      cases cut : J.side g with
      | nil => simp
      | cons b Q =>
        rw [cut] at ord he
        obtain rfl : x=b := Option.some.inj he
        intro z hz
        rcases List.mem_cons.mp hz with rfl|tail
        · exact ge
        · exact ge.trans ((List.pairwise_cons.mp ord).1 _ tail).le
    · obtain rfl := Option.some.inj e
      exact (l.below.not_ge ge).elim
  | @climb x R j lt path =>
    rcases init with ⟨he,px,yx⟩ | ⟨z,e,l,a,b⟩
    · have low : Lower (J.side g) y x := by
        refine ⟨List.mem_of_mem_head? he.symm,lt,?_⟩
        cases cut : J.side g with
        | nil => simp
        | cons b Q =>
          rw [cut] at ord he
          obtain rfl : x=b := Option.some.inj he
          intro z hz lo
          rcases List.mem_cons.mp hz with rfl|tail
          · exact lo.false.elim
          · exact (lo.asymm ((List.pairwise_cons.mp ord).1 _ tail)).elim
      have ⟨cap,cost⟩ := path.support vis ok low
      exact ⟨cap,by simp [rank,px];omega,by simp [rank,yx];omega⟩
    · obtain rfl := Option.some.inj e
      have ⟨cap,cost⟩ := path.support vis ok l
      exact ⟨cap,by omega,by omega⟩

end Zig.Glide

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
