module

public import DCH.Merger.Machine.ScanPivotNativeTrimBound
import Mathlib.Tactic

/-! The second surviving predecessor delimits unchanged edited input. The marker stays in one of the two prefixes until reached, and no visible edited point can lie on its far side. -/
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

namespace Zig.Trim
open March
variable {x y z q : Point} {edge barrier : Option Point} {P Q seen skipped U V : List Point} {t : Local}

def Stop (J : Inputs) (arc P Q : List Point) (barrier : Option Point) :=
  ∀z∈barrier,z∈P++Q ∧ ∀q∈arc,∀g,z∈J.side g → q∈J.side g → z.1<q.1

def clip (barrier : Option Point) (skipped : List Point) :=
  skipped.takeWhile (fun z => decide (barrier≠some z))

theorem unique_owner {g : Bool} (dis : exclusive J) (a : x∈J.side g) (b : x∈J.side d) : g=d := by
  by_contra ne
  have eq : d=(!g) := by cases d <;> cases g <;> simp_all
  subst d
  exact distinct dis a b rfl

theorem Stop.skip (a : Stop J arc (P++[x]) Q barrier) (ne : barrier≠some x) :
    Stop J arc P Q barrier := by
  intro z hz
  obtain ⟨mem,order⟩ := a _ hz
  have diff : z≠x := fun eq => ne (eq ▸ hz)
  exact ⟨by simpa [diff] using mem,order⟩

theorem Stop.next (a : Stop J (arc++[x]) P Q barrier)
    (site : Slice J left (arc++[x]) right d P Q y) :
    Stop J arc P Q barrier ∧ barrier≠some x := by
  refine ⟨fun z hz => ⟨(a _ hz).1,fun q h => (a _ hz).2 q (List.mem_append_left _ h)⟩,?_⟩
  intro hit
  have vis : x∈J.visible := site.cut ▸ List.mem_append_left _ (List.mem_append_right _ (by simp))
  obtain ⟨g,own⟩ := Retained.visible_owned _ vis
  exact lt_irrefl _ ((a _ hit).2 x (by simp) g own own)

theorem Stop.exchange (a : Stop J (arc++[x]) (P++[x]) Q barrier)
    (site : Slice J left (arc++[x]) right d (P++[x]) Q y) :
    Stop J arc Q P barrier := by
  obtain ⟨rest,ne⟩ := a.next site
  intro z hz
  obtain ⟨mem,ord⟩ := rest.skip ne _ hz
  exact ⟨by simpa [or_comm] using mem,ord⟩

theorem Stop.advance (a : Stop J (arc++[q]) P (Q++[q]) barrier)
    (site : Slice J left (arc++[q]) right d P (Q++[q]) y) :
    Stop J arc P Q barrier := by
  obtain ⟨rest,ne⟩ := a.next site
  intro z hz
  obtain ⟨mem,ord⟩ := rest _ hz
  have diff : z≠q := fun eq => ne (eq ▸ hz)
  exact ⟨by simpa [diff] using mem,ord⟩

theorem Stop.closed (a : Stop J arc P Q barrier) (site : Slice J left arc right d P Q y)
    (hit : P.getLast?=barrier) :
    Slice J left arc right d [] Q y := by
  refine ⟨site.ok,site.dis,site.cut,site.own,⟨_,rfl⟩,?_⟩
  intro z hz own
  have m := site.covers z hz own
  obtain ⟨x,last,ge⟩ := last_ge m site.increasing
  exact False.elim (ge.not_gt ((a x (hit.symm.trans last)).2 z hz d
    (site.candidates x (List.mem_of_getLast? last)) own))

theorem Stop.lower (a : Stop J arc (P++[x]) Q barrier)
    (site : Slice J left arc right d (P++[x]) Q y) (ne : barrier≠some x)
    (hz : z∈barrier) (own : z∈J.side d) : z.1<x.1 := by
  rcases List.mem_append.mp (a.skip ne _ hz).1 with earlier|other
  · exact (List.pairwise_append.mp site.increasing).2.2 _ earlier _ List.mem_cons_self
  · obtain ⟨_,eq⟩ := site.own
    exact False.elim (distinct site.dis own (eq ▸ List.mem_append_left _ other) rfl)

theorem above (walk : Trail J left arc right d P Q y skipped) (fence : Stop J arc P Q barrier) :
    ∀x∈clip barrier skipped,∀z∈barrier,∀g,z∈J.side g → x∈J.side g → z.1<x.1 := by
  induction walk with
  | stop => simp [clip]
  | @skip arc right d P Q x y bad site live reject next ih =>
    by_cases eq : barrier=some x
    · simp [clip,eq]
    intro t ht
    have mem : t∈x::clip barrier bad := by simpa [clip,eq] using ht
    rcases List.mem_cons.mp mem with rfl|later
    · intro z hz g owner here
      have gd := unique_owner site.dis here (site.candidates t (by simp))
      exact fence.lower site eq hz (gd ▸ owner)
    · exact ih (fence.skip eq) _ later
  | exchange site _ _ _ _ ih => exact ih (fence.exchange site)
  | advance site _ _ _ _ ih => exact ih (fence.advance site)

end Zig.Trim

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
