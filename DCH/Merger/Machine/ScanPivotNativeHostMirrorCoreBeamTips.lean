module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamWindow
import Mathlib.Tactic

/-! Identify a suspended splitter's physical end fingers. Its first and last payloads are the actual neighboring source addresses recorded by the two selected guards. -/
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

variable {oldL oldR : PointCertificate X V G}
variable {a₁ : Former oldL T (discretize T G) G} {b₁ : Former oldR T (discretize T G) G}

def Anchored (h : Storage) (i : ℕ) (xs : List ℕ) (c : old_) :=
  ∃j,j∈xs ∧ read h i 0=some (.ptr j) ∧ decode h j=some (CandidateWindow.view (rayRow c))

theorem Anchored.grows (a : Anchored h i xs oldL) (g : Grows h k) :
    Anchored k i xs oldL := by
  obtain ⟨j,m,link,data⟩ := a
  exact ⟨j,m,g.read link,decode_grows g data⟩

theorem end_finger {vs : List (SiteInput X)} {lt : SiteInput X → SiteInput X → Prop}
    (mem : Direct.Junction.Memory h loc tab xs) (anchor : Anchored h i xs oldL)
    (incl : ∀z∈ys,z∈xs) (labels : ys.map (decode h)=vs.map (some ∘ CandidateWindow.view))
    (ordered : vs.Pairwise lt)
    (exists_ : ∃v∈vs,v.p=oldL.origin)
    (bound : ∀v∈vs,∀u : SiteInput X,u.p=oldL.origin → ¬lt v u) :
    ∃j,ys.head?=some j ∧ read h i 0=some (.ptr j) := by
  obtain ⟨j,m,link,data⟩ := anchor
  obtain ⟨u,n,point⟩ := exists_
  have head : vs.head?=some u := by
    cases vs with
    | nil => cases n
    | cons w rest =>
      rcases List.mem_cons.mp n with rfl|inside
      · rfl
      exact (bound _ List.mem_cons_self u point ((List.pairwise_cons.mp ordered).1 _ inside)).elim
  have key : ys.head?.map (decode h)=some (decode h j) := by
    rw [←List.head?_map,labels,List.head?_map,head,data,Option.map_some]
    exact congrArg some (congrArg some (canonical point.symm))
  cases seen : ys.head? with
  | none => simp [seen] at key
  | some a =>
    have eq : decode h a=decode h j := by simpa [seen] using key
    have same := unique_source mem (incl _ (List.mem_of_mem_head? seen)) m eq
    exact ⟨j,congrArg some same,link⟩

theorem tips (mem : Direct.Junction.Memory h loc tab xs)
    (left : Anchored h i xs oldL) (right : Anchored h j xs oldR)
    (rows : SliceRows oldL.origin oldR.origin sl)
    (ord : oldL.origin.1≤oldR.origin.1) (fr : sl.data=tab.data) :
    let ys := segmentOf xs sl
    (∃a,ys.head?=some a ∧ read h i 0=some (.ptr a)) ∧
    (∃b,ys.getLast?=some b ∧ read h j 0=some (.ptr b)) := by
  have w := mem.slice (sl:=sl) fr
  have inc (z) (m : z∈segmentOf xs sl) : z∈xs := List.mem_of_mem_drop (List.mem_of_mem_take m)
  constructor
  · refine end_finger mem left inc w.labels rows.ordered
      (rows.complete _ oldL.rays.vertex ⟨le_rfl,ord⟩) ?_
    intro v hv u eq bad
    exact ((rows.contained _ hv).1.not_gt (bad.trans_eq (congrArg Prod.fst eq)))
  rw [←List.head?_reverse]
  refine end_finger (vs:=sl.items.reverse) mem right (fun z m => inc _ (List.mem_reverse.mp m))
    (by simp only [List.map_reverse,w.labels])
    (lt:=fun a b => b.p.1<a.p.1) (List.pairwise_reverse.mpr rows.ordered) ?_ ?_
  · obtain ⟨v,m,eq⟩ := rows.complete _ oldR.rays.vertex ⟨ord,le_rfl⟩
    exact ⟨v,List.mem_reverse.mpr m,eq⟩
  intro v hv u eq bad
  exact ((rows.contained _ (List.mem_reverse.mp hv)).2.not_gt ((congrArg Prod.fst eq.symm).trans_lt bad))

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
