module

public import DCH.Merger.CreateMarkerArchives
public import DCH.Merger.CreateRetainSite
public import DCH.Merger.GuardLanding
public import DCH.Merger.Machine.StationReadMarks
import Mathlib.Tactic

/-! Merge the clipped vertices and the increasing station marks. Each iteration either advances the station pointer or installs one link on a clipped row. The iteration limit is the sum of the two input lengths. -/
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

variable {data : Exits}
local notation "holds" => StationLine book (Names.atSite n) (Names.port n)

open Set
variable {pins : Point → ℕ} {ps : List Point} {rows : List MarkerRead.Row}

variable {ms : List StationMark} {cur : StationMark} {z : Point}

def advanceMark (x : ℝ) : List StationMark → Option (StationMark × List StationMark)
  | [] => none
  | m::ms => if m.column≤x then some (m,ms) else none

def plant (pins : Point → ℕ) : ℕ → StationMark → List StationMark → List Point → TimeM ℕ (Point → ℕ)
  | 0,_,_,_ => do
    TimeM.tick 1
    return pins
  | _+1,_,_,[] => do
    TimeM.tick 1
    return pins
  | fuel+1,prev,ms,z::zs => do
    TimeM.tick 16
    match advanceMark z.1 ms with
    | some (m,tail) => plant pins fuel m tail (z::zs)
    | none =>
      let out ← plant pins fuel prev ms zs
      return Function.update out z prev.addr

theorem plant_cost (pins : Point → ℕ) (fuel : ℕ) (cur : StationMark)
    (ms : List StationMark) (ps : List Point) :
    (plant pins fuel cur ms ps).time≤16*fuel+1 := by
  induction fuel generalizing cur ms ps with
  | zero => simp [plant]
  | succ n ih =>
    cases ps with
    | nil => simp [plant]
    | cons p ps =>
      simp only [plant,TimeM.time_bind,TimeM.time_tick]
      split
      · rename_i m rest _
        have bound := ih m rest (p::ps)
        omega
      · simp only [TimeM.time_bind,TimeM.time_pure]
        have bound := ih cur ms ps
        omega

theorem plant_frame (pins : Point → ℕ) (fuel : ℕ) (cur : StationMark) (ms : List StationMark)
    (off : z∉ps) : (plant pins fuel cur ms ps).ret z=pins z := by
  induction fuel generalizing cur ms ps with
  | zero => simp [plant]
  | succ n ih =>
    cases ps with
    | nil => simp [plant]
    | cons p ps =>
      simp only [plant,TimeM.ret_bind]
      split
      · exact ih _ _ off
      · simp only [List.mem_cons,not_or] at off
        simp only [TimeM.ret_bind,TimeM.ret_pure,Function.update_of_ne off.1,ih _ _ off.2]

theorem advance_some {x : ℝ} {m : StationMark} {tail : List StationMark}
    (ha : advanceMark x ms=some (m,tail)) : ms=m::tail ∧ m.column≤x := by
  cases ms with
  | nil => simp [advanceMark] at ha
  | cons p ps =>
    simp only [advanceMark] at ha
    split at ha
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ha)
      exact ⟨rfl,by assumption⟩
    · contradiction

theorem advance_none {x : ℝ} (ha : advanceMark x ms=none)
    (sorted : ms.Pairwise fun u w => u.column<w.column) :
    ∀m∈ms,x<m.column := by
  cases ms with
  | nil => simp
  | cons m ms =>
    have lt : x<m.column := by simpa [advanceMark] using ha
    intro u h
    rcases List.mem_cons.mp h with rfl|h
    · exact lt
    · exact lt.trans ((List.pairwise_cons.mp sorted).1 _ h)

structure Found (ms : List StationMark) (z : Point) (i : ℕ) : Prop where
  hit : ∃u∈ms,u.addr=i ∧ u.column≤z.1 ∧ ∀w∈ms,w.column≤z.1 → w.column≤u.column

theorem plant_spec (pins : Point → ℕ) (enough : ms.length+ps.length≤fuel)
    (ordered : (cur::ms).Pairwise fun u w => u.column<w.column)
    (sort : ps.Pairwise fun p q => p.1<q.1) (low : ∀z∈ps,cur.column≤z.1)
    (mem : z∈ps) : Found (cur::ms) z ((plant pins fuel cur ms ps).ret z) := by
  induction fuel generalizing cur ms ps with
  | zero =>
    have pos := List.length_pos_of_mem mem
    omega
  | succ n ih =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      obtain ⟨head_,rest⟩ := List.pairwise_cons.mp sort
      simp only [List.length_cons] at enough
      simp only [plant,TimeM.ret_bind]
      split
      · rename_i m tail eq
        obtain ⟨rfl,le⟩ := advance_some eq
        simp only [List.length_cons] at enough
        have low' (t : Point) (mt : t∈p::ps) : m.column≤t.1 := by
          rcases List.mem_cons.mp mt with rfl|mt
          · exact le
          · exact le.trans (head_ _ mt).le
        obtain ⟨u,mu,id_,col,best⟩ :=
          (ih (by rw [List.length_cons];omega) (List.pairwise_cons.mp ordered).2 sort low' mem).hit
        refine ⟨u,List.mem_cons_of_mem _ mu,id_,col,fun w mw span_ => ?_⟩
        rcases List.mem_cons.mp mw with rfl|mw
        · exact ((List.pairwise_cons.mp ordered).1 _ mu).le
        · exact best _ mw span_
      · rename_i eq
        simp only [TimeM.ret_bind,TimeM.ret_pure]
        by_cases same : z=p
        · subst z
          refine ⟨cur,List.mem_cons_self,by rw [Function.update_self],low _ List.mem_cons_self,?_⟩
          intro m hit le
          rcases List.mem_cons.mp hit with rfl|hit
          · exact le_rfl
          · exact ((advance_none eq (List.pairwise_cons.mp ordered).2 _ hit).not_ge le).elim
        rw [Function.update_of_ne same]
        exact ih (by omega) ordered rest (fun q h => low _ (List.mem_cons_of_mem _ h))
          ((List.mem_cons.mp mem).resolve_left same)

end Stations

end DCH.Merger.Physical.PaperReplace
