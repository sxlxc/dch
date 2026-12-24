module

public import DCH.Unified.Merger.SiteWorklist.Mixed
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

open DCH.Merger Set
namespace Atlas
variable {S T : Finset Point} {H K : Finset Shortcut} {d : Atlas S T H}
  {e : Atlas T S K} {xs ys : List Site} {l r : ℝ}

local notation "Piece" => CertifiedPiece S T H K

def report : Piece → List Point
  | .forward p q _ => (Band.normal p q).endpoints.map EdgeEquality.point
  | .backward p q _ => (Band.normal p q).endpoints.map EdgeEquality.point

def crossings (ps : List Piece) := (ps.flatMap report).dedup

theorem front_report {ps : List Piece} (a : List.Forall₂
    (fun y z => ∃ w, z = CertifiedPiece.forward (d.left y) (d.right y) w) xs ps) :
    ps.flatMap report = d.events xs := by
  induction a with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨w,rfl⟩ := h
    rw [List.flatMap_cons,ih,events,events,List.map_cons,List.flatMap_cons,List.map_append]
    rfl

theorem back_report {ps : List Piece} (a : List.Forall₂
    (fun y z => ∃ w, z = CertifiedPiece.backward (e.left y) (e.right y) w) ys ps) :
    ps.flatMap report = e.events ys := by
  induction a with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨w,rfl⟩ := h
    rw [List.flatMap_cons,ih,events,events,List.map_cons,List.flatMap_cons,List.map_append]
    rfl

theorem Published.exact {ps : List Piece} (rep : Published d e xs ys ps) (z : Point) :
    z ∈ crossings ps ↔ z ∈ d.events xs ++ e.events ys := by
  simp only [crossings,List.mem_dedup]
  induction rep with
  | nil => simp [events]
  | front a _ ih =>
    rw [List.flatMap_append,front_report a,events_append,List.append_assoc,List.mem_append,ih]
    simp only [List.mem_append]
  | back a _ ih =>
    rw [List.flatMap_append,back_report a,events_append,←List.append_assoc,List.mem_append,ih]
    simp only [List.mem_append];tauto

private theorem within {p : Piece} (h : p.lo < p.hi) :
    (report p).Pairwise (fun a b => a.1 ≤ b.1) ∧ ∀ a ∈ report p, a.1 ∈ Icc p.lo p.hi := by
  cases p with
  | forward a b _ | backward a b _ =>
    cases a <;> cases b <;>
      simp_all [report,Band.endpoints,CertifiedPiece.lo,CertifiedPiece.hi,SiteEnd.point,le_of_lt]

theorem ordered {ps : List Piece} (tile : CertifiedPiece.Tiles l r ps) :
    (ps.flatMap report).Pairwise (fun a b => a.1 ≤ b.1) ∧
    (∀ z ∈ ps.flatMap report, z.1 ∈ Icc l r) ∧ l ≤ r := by
  induction ps generalizing l with
  | nil => simp [show l = r from tile]
  | cons p ps ih =>
    obtain ⟨rfl,lt,tail⟩ := tile
    obtain ⟨pair,range,le⟩ := ih tail
    obtain ⟨a,b⟩ := within lt
    rw [List.flatMap_cons]
    refine ⟨List.pairwise_append.mpr ⟨a,pair,?_⟩,?_,lt.le.trans le⟩
    · exact fun x hx y hy => (b x hx).2.trans (range y hy).1
    intro z m
    rcases List.mem_append.mp m with h|h
    · exact ⟨(b z h).1,(b z h).2.trans le⟩
    exact ⟨lt.le.trans (range z h).1,(range z h).2⟩

end Atlas

end DCH.Unified.Merger.SiteWorklist
