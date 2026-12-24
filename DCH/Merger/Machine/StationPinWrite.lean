module

public import DCH.Merger.CreateMarkerArchives
public import DCH.Merger.CreateRetainSite
public import DCH.Merger.GuardLanding
public import DCH.Merger.Machine.StationPinScan
import Mathlib.Tactic

/-! Populate the two exit fields of each stored station and the single outgoing pointer of each supplied clipped row. The same procedure handles a fresh archive and a changed interval. -/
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

structure GuideFields where
  exits : Exits
  pins : Point → ℕ

def Guide.fields (g : Guide) : GuideFields := ⟨g.exits,g.pins⟩

def GuideFields.write (old : GuideFields) (book : StationStore) (start : ℕ)
    (rows : List MarkerRead.Row) (ps : List Point) : TimeM ℕ GuideFields := do
  let ms ← readMarks book start rows
  let data ← writeExits old.exits ms
  TimeM.tick (6*ms.length+6*ps.length+8)
  let m::ms := ms | return ⟨data,old.pins⟩
  let out ← plant old.pins (ms.length+ps.length) m ms ps
  return ⟨data,out⟩

variable {old now : GuideFields}

structure Refreshed (n : Names) (site : Sites tab a b) (old now : GuideFields)
    (ps : List Point) : Prop where
  exits : now.exits.Valid n site
  retained : ∀i∉(keys site).map n.id,now.exits i=old.exits i
  links : ∀z∈ps,∃p,site.Landing z.1 p ∧ now.pins z=n.atSite p
  held : ∀z∉ps,now.pins z=old.pins z

theorem addr_marks (n : Names) (site : Sites tab a b) :
    (marks n site).map StationMark.addr=(keys site).map n.id := by
  simp only [marks,keys,List.map_map]
  rfl

theorem mark_found (z : Point) {i : ℕ} (h : Found (marks n site) z i) :
    ∃p,site.Landing z.1 p ∧ i=n.atSite p := by
  obtain ⟨u,m,id_,low,last⟩ := h.hit
  obtain ⟨p,mp,rfl⟩ := List.mem_map.mp m
  exact ⟨p,⟨mp,low,fun q mq le => last _ (List.mem_map_of_mem (f:=mark n) mq) le⟩,id_.symm⟩

theorem GuideFields.written (old : GuideFields) (line : holds site)
    (nd : ((keys site).map n.id).Nodup)
    (ord : ps.Pairwise fun z w => z.1<w.1) (low : ∀z∈ps,a.point.1≤z.1) :
    let call := old.write book (n.atSite a) site.scanRows ps
    Refreshed n site old call.ret ps ∧
      call.time≤50*site.records.length+22*ps.length+45 := by
  let ms := site.records.map (mark n)
  have exact_ : marks n site=mark n a::ms := rfl
  have bound := readMarks_cost book (n.atSite a) site.scanRows
  rw [Sites.scan_size] at bound
  have limit := plant_cost old.pins (ms.length+ps.length) (mark n a) ms ps
  have count : ms.length=site.records.length := List.length_map _
  have sorted : (mark n a::ms).Pairwise (fun u v => u.column<v.column) := by
    rw [←exact_]
    exact List.pairwise_map.mpr (site.sorted_entries.imp fun h => h.1)
  have uniq : ((mark n a::ms).map StationMark.addr).Nodup := by rw [←exact_,addr_marks];exact nd
  simp only [GuideFields.write,TimeM.ret_bind,TimeM.time_bind,readMarks_exact line,
    writeExits_cost,TimeM.ret_pure,TimeM.time_tick,TimeM.time_pure,exact_,List.length_cons]
  refine ⟨⟨?_,?_,?_,fun z off => plant_frame _ _ _ _ off⟩,by omega⟩
  · intro p m
    exact writeExits_hit old.exits (v:=mark n p) uniq
      (by rw [←exact_];exact List.mem_map_of_mem m)
  · intro i off
    exact writeExits_frame (i:=i) old.exits (mark n a::ms) (by rw [←exact_,addr_marks];exact off)
  · intro z m
    apply mark_found
    rw [exact_]
    exact plant_spec _ le_rfl sorted ord low m

end Stations

end DCH.Merger.Physical.PaperReplace
