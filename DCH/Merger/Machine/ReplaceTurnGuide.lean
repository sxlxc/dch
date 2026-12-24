module

public import DCH.Merger.Machine.ReplaceTurnStations

/-! Publish search exits and fingers at the clipped rows, charging the reconstruction of that stream as well as traversals of the station and contact records. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean ClipAccess
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

namespace Switch
variable {h : Storage} {root : ℕ} {xs : List Cell} {u w : Cell}

open Startup Startup.Source
open Reclaim (Keeps)
variable {u : Layout} {q : Point} {c : Cell} {i j : ℕ}
local notation "N" => I.left.length+I.right.length

open Reclaim
variable {X : Finset Point} {old : Depot I d X}
  {w₀ : Depot I d (I.side (!d)).toFinset}
  {a : Panel I d}

open Startup.Matching
namespace Panel
variable {ids : List ℕ} {n : ℕ} {addr : Tagged → ℕ}

open Stations Catalog Install
namespace Directory
variable {v : Directory a}

local notation "sites_" => Panel.main a
local notation "ks_" => Catalog.input (sites_)
local notation "len_" => List.length (Sites.records (sites_))
local notation "fs_" => Catalog.Tables.fixed (Directory.data v)
local notation "rs_" => Catalog.Tables.crossings (Directory.data v)

def suffix (a : Panel I d) := a.clipped.ret.filter (fun q => decide (a.low.point.1≤q.1))

def guides (v : Directory a) : TimeM ℕ GuideFields := do
  TimeM.tick (28*(a.main.records.length+1)+12*a.clipped.ret.length+10)
  Install.clear.write v.book.ret (Install.first v.switches.ret) a.main.scanRows (suffix a)

theorem suffix_mem (a : Panel I d) (q : Point) :
    q∈suffix a ↔ q∈a.clipped.ret ∧ a.low.point.1≤q.1 := by
  rw [suffix,List.mem_filter,decide_eq_true_eq]

theorem Valid.guide (ok : v.Valid) (gp : GeneralPosition I.points) (ex : exclusive I) :
    v.guides.ret.exits.Valid v.names a.main ∧ Pinned a.main v.names v.guides.ret.pins ∧
    v.guides.time≤78*len_+34*a.clipped.ret.length+83 := by
  have line := (ok.linked gp ex).1
  have uniq := names_unique ok.housed gp ex
  have clip := ok.base.clipped.1
  have sort : sortedView a.clipped.ret := clip.symm ▸ upperChain_increasing _
  have sorted : sortedView (suffix a) := List.Pairwise.filter _ sort
  have lo : ∀q∈suffix a,a.low.point.1≤q.1 := fun q m => ((suffix_mem a q).mp m).2
  have first_ : Install.first v.switches.ret=v.names.atSite a.low := by
    rw [ok.switch_args]
    rfl
  obtain ⟨done,bill⟩ := GuideFields.written Install.clear (ps:=suffix a) line uniq sorted lo
  simp only [Directory.guides,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,first_]
  refine ⟨done.exits,?_,?_⟩
  · intro q m range _
    apply done.links
    refine (suffix_mem _ _).mpr ⟨?_,range.1⟩
    rwa [clip,mem_upperChain,upperVertices,discretize_exact]
  · have count : (suffix a).length≤a.clipped.ret.length := List.length_filter_le ..
    omega

def extra (v : Directory a) :=
  a.clipped.time+v.seeds.time+11*(a.main.records.length+1)+1+
    v.switches.time+v.book.time+v.guides.time+18

theorem Valid.bound (ok : v.Valid) (gp : GeneralPosition I.points) (ex : exclusive I) :
    v.extra≤3000*(1+I.left.length+I.right.length) := by
  have count : (ks_).length=len_+1 := by rw [input,List.length_map,List.length_cons]
  have width : (fs_).length=(I.side (!d)).length := by
    rw [←List.length_map (f:=Prod.fst),ok.table.choice.points]
  have sum : (I.side d).length+(I.side (!d)).length=N := by
    cases d
    · rfl
    · exact Nat.add_comm _ _
  have cut := ok.base.clipped.2
  have cost := ok.seeded.2
  have call := Catalog.ports_time d (fs_) (rs_) (ks_)
  have ins := (ok.linked gp ex).2
  have finish := (ok.guide gp ex).2.2
  have space := ok.base.volume
  unfold ArchiveSpace.volume at space
  unfold extra switches
  omega

end Directory

end Panel

end Switch

end DCH.Merger.Physical.PaperReplace
