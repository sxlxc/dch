module

public import DCH.Merger.SearchSpineAdjacent
public import DCH.Merger.Machine.StationSeekNear
import Mathlib.Tactic

/-! The two bounded guard searches use just the interleaved links and
the exits at the visited endpoints. The old station directory is a
specification against which the concrete walk is checked. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

open ReverseWing Links
variable {S T V : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable T} {table : CandidateTable S}
  {p q r : SiteEnd T S K} {u w i j : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands} {g : Store}
local notation "End" => SiteEnd S T H

variable {part : ss.Local i j} {v : SpliceView} {l r' : Point}

open Physical.PaperReplace Physical.PaperReplace.EqualityIndex
variable {book : StationStore} {names : Stations.Names} {data : Stations.Exits}
  {d : Bool} {h : ℝ} {es : List (SiteEnd S T H)} {fuel : ℕ} {z : SiteEnd S T H}

def test (d : Bool) (h : ℝ) (v : Option Signal) : Bool :=
  match v with
  | none => false
  | some x => decide (key d (if d then x.left else x.right) ≤ key d h)

def move (g : Store) (d : Bool) (i : Ref) := if d then g.next i else g.prev i

/-- Six units for the field reads in probe, six for the loop, comparison
and directional link read. The result is a pointer, including a possible
pointer to the terminal header. -/
def seek (g : Store) (d : Bool) (h : ℝ) : ℕ → Ref → TimeM ℕ (Option Ref)
  | 0,_ => do
    TimeM.tick 1
    return none
  | m+1,i => do
    let recd ← probe g i
    TimeM.tick 6
    if test d h recd then return some i
    seek g d h m (move g d i)

theorem seek_time (g : Store) (d : Bool) (h : ℝ) (fuel : ℕ) (i : Ref) :
    (seek g d h fuel i).time≤12*fuel+1 := by
  induction fuel generalizing i with
  | zero => simp [seek]
  | succ m ih =>
    simp only [seek,TimeM.time_bind,TimeM.time_tick,probe_time]
    split
    · simp;omega
    · have prev := ih (move g d i)
      omega

def Hop (g : Store) (terminal : Point) (d : Bool) (i j : End) :=
  move g d (address terminal i)=address terminal j

theorem match_test (light : (probe g (address b i)).ret=some (signal i))
    (label_ : data (names.atSite i)=Stations.exits i) :
    test d h (probe g (address b i)).ret=Stations.inside data d (names.atSite i) h ∧
    (Stations.inside data d (names.atSite i) h=true ↔ Stations.eligible d h i) := by
  simp only [light,Stations.inside,label_,decide_eq_true_eq]
  constructor
  · cases i <;> rfl
  · cases d <;> rfl

theorem match_seek (enough : es.length<fuel)
    (path : (i::es).IsChain (Hop g b d))
    (old : (i::es).IsChain (Stations.Joined book names d))
    (lights : ∀u∈i::es, (probe g (address b u)).ret=some (signal u))
    (labels : ∀u∈i::es, data (names.atSite u)=Stations.exits u)
    (target : ∃u∈i::es, Stations.eligible d h u) :
    ∃u∈i::es, (Stations.seek book data d h fuel (names.atSite i)).ret=some (names.atSite u) ∧
      (seek g d h fuel (address b i)).ret=some (address b u) := by
  induction es generalizing i fuel with
  | nil =>
    obtain ⟨u,m,ok⟩ := target
    obtain rfl := List.mem_singleton.mp m
    cases fuel with
    | zero => exact (Nat.not_lt_zero _ enough).elim
    | succ =>
      obtain ⟨eq,iff⟩ := match_test (d:=d) (h:=h) (names:=names)
        (lights _ List.mem_cons_self) (labels _ List.mem_cons_self)
      exact ⟨_,List.mem_cons_self,by simp [Stations.seek,iff.mpr ok],by simp [seek,eq,iff.mpr ok]⟩
  | cons j tail ih =>
    cases fuel with
    | zero => exact (Nat.not_lt_zero _ enough).elim
    | succ f =>
      obtain ⟨eq,iff⟩ := match_test (d:=d) (h:=h) (names:=names)
        (lights _ List.mem_cons_self) (labels _ List.mem_cons_self)
      by_cases ok : Stations.eligible d h i
      · exact ⟨_,List.mem_cons_self,by simp [Stations.seek,iff.mpr ok],by simp [seek,eq,iff.mpr ok]⟩
      obtain ⟨hd,tl⟩ := List.isChain_cons_cons.mp path
      obtain ⟨oldHd,oldTl⟩ := List.isChain_cons_cons.mp old
      obtain ⟨t,m,yes⟩ := target
      have mem := (List.mem_cons.mp m).resolve_left (fun eq => ok (eq ▸ yes))
      obtain ⟨u,mu,prev,ans⟩ := ih (fuel:=f) (Nat.lt_of_succ_lt_succ enough)
        tl oldTl (fun z mz => lights z (List.mem_cons_of_mem _ mz))
        (fun z mz => labels z (List.mem_cons_of_mem _ mz)) ⟨t,mem,yes⟩
      unfold Hop at hd
      unfold Stations.Joined at oldHd
      exact ⟨u,List.mem_cons_of_mem _ mu,by simp [Stations.seek,iff,ok,oldHd,prev],
        by simp [seek,eq,iff,ok,hd,ans]⟩

end Spine
end DCH.Merger.ReversePatch
