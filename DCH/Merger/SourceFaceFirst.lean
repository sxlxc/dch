module

public import DCH.Merger.SourceFaceSelect
public import DCH.Merger.CreateForwardBounds
import Mathlib.Tactic

/-! Find a forward-zone station seed from the first clipped contact, even if the left source vertex is strictly above a shortcut. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay ApplyShortcuts Reestablish
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace SourceFace
variable {l r p q v : Point} {L R D : List Point} {x : ℝ}
local notation "B" => clippedRegion (upperClosure T) H

open CreateShortcuts
variable {old : List CutGuard} {g : CutGuard} {k : Shortcut} {edge : Point → Option CutGuard}

open Historical Cslib.Algorithms.Lean

def earliest : List Point → TimeM ℕ (Option Point)
  | [] => do
    TimeM.tick 1
    return none
  | p::ps => do
    TimeM.tick 8
    match ← earliest ps with
    | none => return some p
    | some q => return some (if p.1≤q.1 then p else q)

theorem earliest_time (ps : List Point) : (earliest ps).time=8*ps.length+1 := by
  induction ps with
  | nil => simp [earliest]
  | cons p ps ih =>
    simp only [earliest,TimeM.time_bind,TimeM.time_tick,List.length_cons,ih]
    split <;> simp only [TimeM.time_pure] <;> omega

theorem earliest_spec (nonempty : L≠[]) :
    ∃q∈L,(earliest L).ret=some q ∧ ∀p∈L,q.1≤p.1 := by
  induction L with
  | nil => contradiction
  | cons p ps ih =>
    by_cases e : ps=[]
    · subst ps
      exact ⟨p,List.mem_cons_self,by simp [earliest]⟩
    obtain ⟨q,m,result,low⟩ := ih e
    simp only [earliest,TimeM.ret_bind,result,TimeM.ret_pure]
    by_cases h : p.1≤q.1
    · exact ⟨p,List.mem_cons_self,by rw [ite_eq_left h],fun z mz =>
        (List.mem_cons.mp mz).elim (fun eq => by rw [eq]) (fun hit => h.trans (low z hit))⟩
    · exact ⟨q,List.mem_cons_of_mem _ m,by rw [ite_eq_right h],fun z mz =>
        (List.mem_cons.mp mz).elim (fun eq => by rw [eq];exact le_of_not_ge h) (low z)⟩

theorem Contacts.first_zone (data : Contacts T H l.1 r.1 L)
    (index : Extents T H old) (contact : Covered T H l.1 r.1)
    (cuts : ∀g∈H,g.Local (upperClosure S) (upperClosure T))
    (vert : l∈upperVertices T) (zone : l.1∈forwardZone S T H)
    (span_ : ∀x∈Icc l.1 r.1,InnerSpan (UpperChain S) x) :
    ∃q,(earliest L).ret=some q ∧ q∈ClippedChain T H ∧ q.1∈Icc l.1 r.1 ∧ q.1∈forwardZone S T H := by
  obtain ⟨q,m,result,low⟩ := earliest_spec (data.seen.mpr contact)
  obtain ⟨clipped,pos⟩ := (data _).mp m
  refine ⟨q,result,clipped,pos,?_⟩
  have fair (p) (mp : p∈ClippedChain T H) (in_ : p.1∈Icc l.1 r.1) : q.1≤p.1 :=
    low p ((data _).mpr ⟨mp,in_⟩)
  have col : l.1∈Icc l.1 r.1 := ⟨le_rfl,pos.1.trans pos.2⟩
  by_cases visible : ∀k∈H,l.2≤k.height l.1
  · rw [le_antisymm (fair _ (real_mem vert visible) col) pos.1]
    exact zone
  push Not at visible
  obtain ⟨k,mk,above⟩ := visible
  obtain ⟨g,mg,rfl⟩ := (index.members _).mp mk
  have reach := owner_range index mg vert above
  obtain ⟨p,mp,at_,tip_⟩ := touched index contact mg reach col
  apply extent_zone (span_ _ pos) (cuts _ mk) cuts
  rw [index.geometry _ mg]
  refine ⟨reach.1.trans pos.1,(fair _ mp at_).trans ?_⟩
  rcases tip_ with rfl|rfl
  · exact g.width
  · exact le_rfl

end SourceFace

end DCH.Merger
