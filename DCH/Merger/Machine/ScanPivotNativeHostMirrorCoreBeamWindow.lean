module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamStart
public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverQuery
import Mathlib.Tactic

/-! The stationary payload table is still available after all shots. Each selected endpoint's source is unique among the actual source addresses. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Beam
open HullScan Set

variable {r : Probe} {e : Edge} {p q z : Point} {a b : HPoint} {u v x y c : ℝ}
variable {s t w : Mem}
open Shadow EqualityIndex
variable {adj : Option Point} {right : Bool}
variable {X : Finset Point} {row : SiteInput X} {node i j : ℕ}
variable {L : List Point} {loc : Point→ℕ} {idx : ℕ} {cur : EdgeCursor L} {h : Storage}
variable {dir : Bool}
open Historical
variable {T : Finset Point} {G : Finset Shortcut} {lo hi : ℝ} {next : Word}
local notation "roof_" => UpperChain (discretize T G)
local notation "ray_" => PointCertificate X T G
variable {cert : PointCertificate X T G} {array : AlignedArray (UpperChain (discretize T G)) lo hi}

local notation "initial_" => InitialEnd X T (discretize T G) G
variable {end_ : InitialEnd X T (discretize T G) G}

variable {V : Finset Point} {tab : CandidateTable X}
local notation "prior_" => SiteEnd X V G
local notation "edited_" => Updated T (discretize T G) G
local notation "old_" => PointCertificate X V G
variable {l m n : SiteEnd X V G} {addr : SiteEnd X V G→ℕ}

variable {left right_ : InitialEnd X T (discretize T G) G}
variable {low high prev front tip rest : Word}

variable {arr : ColumnArray (UpperChain (discretize T G))}
variable {a₀ : Updated T (discretize T G) G l} {b₀ : Updated T (discretize T G) G m}

variable {sites : Sites tab l n} {base : Finset ℕ} {bands : List (SiteBand X T G)}

open Direct.Junction OracleArray
variable {xs ys : List ℕ} {sl : Slice (SiteInput X)} {k : Storage}

theorem extension (g : Grows h k) : Physical.Extends h k := by
  intro i row old
  have live := Finmap.mem_of_lookup_eq_some old
  obtain ⟨y,present⟩ := Finmap.mem_iff.mp (g.1 live)
  have eq : y=row := by
    funext f
    have rd := g.2 _ live f
    simpa [FingerTree.Code.read,present,old] using rd
  exact eq ▸ present

theorem memory_grows (mem : Direct.Junction.Memory h loc tab xs) (g : Grows h k) :
    Direct.Junction.Memory k loc tab xs := by
  obtain ⟨⟨nd,⟨a,left⟩,⟨b,right⟩⟩,labels,names⟩ := mem
  refine ⟨⟨nd,⟨a,g.links left⟩,⟨b,g.links right⟩⟩,Eq.trans ?_ labels,Eq.trans ?_ names⟩
  · apply List.map_congr_left
    intro i m
    have hit : decode h i∈xs.map (decode h) := List.mem_map_of_mem m
    rw [labels] at hit
    obtain ⟨v,_,key⟩ := List.mem_map.mp hit
    exact (decode_grows g key.symm).trans key
  apply List.map_congr_left
  intro i m
  have hit : read h i 2∈xs.map (fun j => read h j 2) := List.mem_map_of_mem m
  rw [names] at hit
  obtain ⟨v,_,key⟩ := List.mem_map.mp hit
  exact (g.read key.symm).trans key

theorem unique_source (mem : Direct.Junction.Memory h loc tab xs)
    (hi : i∈xs) (hj : j∈xs) (eq : decode h i=decode h j) : i=j := by
  let key (v : Option CandidateWindow.Row) := ((v.map CandidateWindow.Row.point).getD (0,0))
  have mapped : xs.map (key ∘ decode h)=UpperChain X := by
    rw [←List.map_map,mem.labels,List.map_map]
    exact tab.points
  have nd : (xs.map (key ∘ decode h)).Nodup := by
    rw [mapped]
    exact (upperChain_increasing _).imp (by intro x y lt same;exact lt.ne (congrArg Prod.fst same))
  exact List.inj_on_of_nodup_map nd hi hj (congrArg key eq)

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
