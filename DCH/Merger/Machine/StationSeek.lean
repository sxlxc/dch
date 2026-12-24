module

public import DCH.Merger.GuardLanding
public import DCH.Merger.Machine.StationKeys
import Mathlib.Tactic

/-! A guard walk from a clipped vertex or a saved crossing. Each visit reads a facing exit and follows at most one station link. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open EqualityIndex Historical GuardIndex Cslib.Algorithms.Lean
open scoped Classical


namespace Stations

variable {book out : StationStore} {i j k : ℕ}

open Overlay
variable {S T V : Finset Point} {G H : Finset Shortcut} {tab : CandidateTable S}
  {a b c : SiteEnd S T G} {site : Sites tab a b} {v : StationSeed}
  {x y : SiteKey} {ks : List SiteKey}

variable {p q r : SiteEnd S T G} {part : site.Local p q} {n : Names}
  {g : Bool} {h : ℝ} {fuel : ℕ} {es : List (SiteEnd S T G)}
local notation "End" => SiteEnd S T G

abbrev Exits := ℕ → ℝ × ℝ

def exits (p : End) : ℝ × ℝ := (p.toLeft.1,p.toRight.1)
def Exits.Valid (data : Exits) (n : Names) (site : Sites tab a b) :=
  ∀p∈a::site.records,data (n.atSite p)=exits p

def stepId (book : StationStore) (g : Bool) (i : ℕ) :=
  if g then following book i else previous book i

def inside (data : Exits) (g : Bool) (i : ℕ) (h : ℝ) :=
  decide (key g (if g then (data i).1 else (data i).2) ≤ key g h)

def seek (book : StationStore) (data : Exits) (g : Bool) (h : ℝ) : ℕ → ℕ → TimeM ℕ (Option ℕ)
  | 0,_ => do
    TimeM.tick 1
    return none
  | m+1,i => do
    TimeM.tick 12
    if inside data g i h then return some i
    seek book data g h m (stepId book g i)

theorem seek_time (book : StationStore) (data : Exits) (g : Bool) (h : ℝ) (fuel i : ℕ) :
    (seek book data g h fuel i).time≤12*fuel+1 := by
  induction fuel generalizing i with
  | zero => simp [seek]
  | succ m ih =>
    simp only [seek,TimeM.time_bind,TimeM.time_tick]
    split
    · simp;omega
    · have prev := ih (stepId book g i)
      omega

variable {data : Exits}

def Joined (book : StationStore) (n : Names) (g : Bool) (p q : End) :=
  stepId book g (n.atSite p)=n.atSite q

def eligible (g : Bool) (h : ℝ) (p : End) := key g (face g p).1≤key g h

theorem seek_hit (enough : es.length<fuel)
    (path : (p::es).IsChain (Joined book n g))
    (labels : ∀u∈p::es,data (n.atSite u)=exits u)
    (target : ∃u∈p::es,eligible g h u) :
    ∃u∈p::es,eligible g h u ∧ (seek book data g h fuel (n.atSite p)).ret=some (n.atSite u) := by
  induction es generalizing p fuel with
  | nil =>
    obtain ⟨u,m,ok⟩ := target
    have um := List.mem_singleton.mp m
    subst u
    cases fuel with
    | zero => omega
    | succ f =>
      have yes : inside data g (n.atSite p) h := by
        simp only [inside,labels p List.mem_cons_self,decide_eq_true_eq]
        cases g <;> exact ok
      exact ⟨p,List.mem_cons_self,ok,by simp [seek,yes]⟩
  | cons q tail ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      by_cases ok : eligible g h p
      · have yes : inside data g (n.atSite p) h := by
          simp only [inside,labels p List.mem_cons_self,decide_eq_true_eq]
          cases g <;> exact ok
        exact ⟨p,List.mem_cons_self,ok,by simp [seek,yes]⟩
      have no : ¬inside data g (n.atSite p) h := by
        simp only [inside,labels p List.mem_cons_self,decide_eq_true_eq]
        cases g <;> exact ok
      obtain ⟨hd,tl⟩ := List.isChain_cons_cons.mp path
      obtain ⟨t,m,yes⟩ := target
      have mem := (List.mem_cons.mp m).resolve_left (fun eq => ok (eq ▸ yes))
      obtain ⟨u,mu,hit,ans⟩ := ih (fuel:=f) (by simp only [List.length_cons] at enough;omega)
        tl (fun z mz => labels z (List.mem_cons_of_mem _ mz)) ⟨t,mem,yes⟩
      unfold Joined at hd
      exact ⟨u,List.mem_cons_of_mem _ mu,hit,by simp [seek,no,hd,ans]⟩

end Stations

end DCH.Merger.Physical.PaperReplace
