module

public import DCH.Merger.CreateMarkerArchives
public import DCH.Merger.CreateRetainSite
public import DCH.Merger.GuardLanding
public import DCH.Merger.Machine.StationPinWrite
public import DCH.Merger.Machine.CreateTapePaste
import Mathlib.Tactic

/-! The paid buffer has an extra predecessor. Keep it when its column equals the left endpoint. Replace precisely the open interval of the redraw and retain the two shoulders in order. -/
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

open ClipAccess CreateShortcuts Reestablish
variable {lo hi L R mid : ℝ} {buf : Buffer} {N : Finset Shortcut} {strip : List Point}

def bandRows (buf : Buffer) (strip : List Point) (L lo hi R : ℝ) :=
  ((fromBuffer buf).filter fun z => decide (z.1∈Icc L lo)) ++ strip ++
    ((fromBuffer buf).filter fun z => decide (z.1∈Icc hi R))

def collectRows (buf : Buffer) (strip : List Point) (L lo hi R : ℝ) : TimeM ℕ (List Point) := do
  TimeM.tick (36*buf.middle.length+12*strip.length+48)
  return bandRows buf strip L lo hi R

theorem collect_length (buf : Buffer) (strip : List Point) (L lo hi R : ℝ) :
    (collectRows buf strip L lo hi R).ret.length≤2*buf.middle.length+strip.length+2 := by
  have short : (fromBuffer buf).length≤buf.middle.length+1 := by
    unfold fromBuffer
    cases buf.previous <;> simp
  have left : ((fromBuffer buf).filter fun z => decide (z.1∈Icc L lo)).length≤(fromBuffer buf).length :=
    List.length_filter_le ..
  have right : ((fromBuffer buf).filter fun z => decide (z.1∈Icc hi R)).length≤(fromBuffer buf).length :=
    List.length_filter_le ..
  simp only [collectRows,TimeM.ret_bind,TimeM.ret_pure,bandRows,List.length_append]
  omega

theorem closed_buffer (cur : Cursor (UpperChain (discretize T G)) mid) (pos : mid∈Icc L R) :
    let buf := cur.collect L R
    sortedView (fromBuffer buf) ∧ (∀p : Point,p.1∈Icc L R → (p∈fromBuffer buf ↔ p∈ClippedChain T G)) := by
  have walk := bufferWalk cur pos
  have sorted : sortedView (fromBuffer (cur.collect L R)) :=
    walk.order.imp fun {a b} h => lt_of_not_ge fun le => h.not_ge (max_le_max le le_rfl)
  obtain ⟨left,right,eq,prev,_,_,_,_,_⟩ := cur.collect_spec pos (upperChain_increasing _)
  refine ⟨sorted,fun p col => ?_⟩
  have clip : p∈UpperChain (discretize T G) ↔ p∈ClippedChain T G := by
    simp only [mem_upperChain,upperVertices,discretize_exact,ClippedChain]
  rw [fromBuffer,List.mem_append]
  constructor
  · rintro (m|m)
    · apply clip.mp
      rw [eq]
      apply List.mem_append_left
      apply List.mem_append_left
      rw [prev] at m
      exact List.mem_of_mem_getLast? (Option.mem_toList.mp m)
    · apply clip.mp
      rw [eq]
      exact List.mem_append_left _ (List.mem_append_right _ m)
  intro m
  rcases col.1.eq_or_lt with eq|lt
  · exact .inl (Option.mem_toList.mpr (walk.predecessor p ⟨clip.mpr m,eq.ge,fun _ _ h => h.trans_eq eq⟩))
  · exact .inr ((walk.scan p ⟨lt,col.2⟩).mpr m)

theorem band_exact (cur : Cursor (UpperChain (discretize T G)) mid)
    (low : L≤lo) (high : hi≤R) (inside : mid∈Ioo lo hi)
    (same : ∀p : Point,p.1∉Ioo lo hi → (p∈ClippedChain T G ↔ p∈ClippedChain T N))
    (changed : strip=inner T N lo hi) :
    let ps := (collectRows (cur.collect L R) strip L lo hi R).ret
    sortedView ps ∧ ∀p : Point,p∈ps ↔ p∈ClippedChain T N ∧ p.1∈Icc L R := by
  have width := inside.1.trans inside.2
  obtain ⟨sort,mem⟩ := closed_buffer cur ⟨low.trans inside.1.le,inside.2.le.trans high⟩
  have order : sortedView strip := by
    rw [changed]
    exact (upperChain_increasing _).filter _
  have center (p : Point) : p∈strip ↔ p∈ClippedChain T N ∧ p.1∈Ioo lo hi := by
    rw [changed,inner_iff]
  simp only [collectRows,TimeM.ret_bind,TimeM.ret_pure,bandRows]
  constructor
  · refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨sort.filter _,order,?_⟩,sort.filter _,?_⟩
    · intro p mp q mq
      exact (of_decide_eq_true (List.mem_filter.mp mp).2).2.trans_lt ((center q).mp mq).2.1
    · intro p mp q mq
      have ge := (of_decide_eq_true (List.mem_filter.mp mq).2).1
      rcases List.mem_append.mp mp with lp|cp
      · exact (of_decide_eq_true (List.mem_filter.mp lp).2).2.trans_lt (width.trans_le ge)
      · exact ((center p).mp cp).2.2.trans_le ge
  intro p
  simp only [List.mem_append,List.mem_filter,decide_eq_true_eq,center]
  constructor
  · rintro ((⟨m,h⟩|⟨hit,h⟩)|⟨m,h⟩)
    · have col : p.1∈Icc L R := ⟨h.1,h.2.trans (width.le.trans high)⟩
      exact ⟨(same p (fun u => h.2.not_gt u.1)).mp ((mem _ col).mp m),col⟩
    · exact ⟨hit,low.trans h.1.le,h.2.le.trans high⟩
    · have col : p.1∈Icc L R := ⟨low.trans (width.le.trans h.1),h.2⟩
      exact ⟨(same p (fun u => h.1.not_gt u.2)).mp ((mem _ col).mp m),col⟩
  rintro ⟨v,col⟩
  rcases le_or_gt p.1 lo with l|l
  · exact .inl (.inl ⟨(mem _ col).mpr ((same p (fun u => l.not_gt u.1)).mpr v),col.1,l⟩)
  rcases lt_or_ge p.1 hi with r|r
  · exact .inl (.inr ⟨v,l,r⟩)
  exact .inr ⟨(mem _ col).mpr ((same p (fun u => r.not_gt u.2)).mpr v),r,col.2⟩

end Stations

end DCH.Merger.Physical.PaperReplace
