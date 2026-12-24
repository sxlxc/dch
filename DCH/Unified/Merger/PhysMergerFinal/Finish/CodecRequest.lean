module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecIssue
import Mathlib.Tactic

/-! Seat the physical request between protected lanes and prove that every perturbation uses the same machine query. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane
variable {start : State} {owner : TaggedPoint → Word}

open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

variable {idx : IncidentRec} {base outer extra patch z : Heap} {tab : IncidentTable}
  {s t : Full} {e : Option Endpoints}

open Set Overlay
variable {S T : Finset Point} {o : OwnerRec} {z₀ : SiteData}

open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
variable {A B : Inputs} {q : Point}

open Start.Bridge
open SymbolicBridgeSearch (SymSep SymSepRow)
open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {pool : Finset Point} {item : Event} {m n : Mem}

theorem Guard.point (guard : Guard y g J G) (inc : Contains g h)
    (m : v ∈ y.lane d) : SymbolicBridgeSearch.TaggedPointRow h v.node v.point := by
  obtain ⟨_,_,eq⟩ := List.append_of_mem m
  obtain ⟨_,_,_,_,rd⟩ := TaggedLane.read (guard.1 _) eq
  exact ⟨_,inc _ _ rd,rfl,rfl,rfl⟩

theorem Guard.request (guard : Guard y g J G)
    (model : Forecast x y I J K G b false a lo hi pkt vs)
    (lay : HistoricalLayout x root I K u h)
    (mem : o ∈ DisjointCoreFront.owners x)
    (old : Quartet x o l r) (now : Quartet y o l r)
    (inc : Contains g m.heap) (free : i ∉ m.heap) (j : ℕ) :
    ∃ qry, Solution (askHeap m.heap o l r i) J.points (requests o l r i j) qry ∧
      ∀ᶠ τ in levels, Located y (retarget (requests o l r i j) qry) τ := by
  have sub : Contains g (askHeap m.heap o l r i) := by
    intro k row rd
    have ne : k ≠ i := fun eq => free (eq ▸ Finmap.mem_of_lookup_eq_some (inc _ _ rd))
    exact (Finmap.lookup_insert_of_ne _ ne).trans (inc _ _ rd)
  have pool (d) : InPool (y.lane d) J.points := by
    intro v m
    apply CutList.active_source (I:=J) (b:=d) (K:=G) (Finset.Subset.refl _)
    rw [←model.src]
    exact List.mem_map_of_mem m
  have back : Backing y g (askHeap m.heap o l r i) J.points (requests o l r i j).query.sep := by
    refine ⟨sub,guard.1,guard.2.1,pool,?_⟩
    intro hit
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp hit
    exact free (Finmap.mem_of_lookup_eq_some (inc _ _ rd))
  apply Start.Bridge.solve back (fun τ => painted τ J G)
  filter_upwards [guard.2.2,guarded_divider lay guard mem old now] with τ legal valid
  obtain ⟨l₁,l₂,left,_,west⟩ := divide (legal.1 _) now.left.mem.1 now.left.mem.2
    (now.left.eval (legal.1 _).order) valid.cols.1
  obtain ⟨r₁,r₂,_,right,east⟩ := divide (legal.1 _) now.right.mem.1 now.right.mem.2
    (now.right.eval (legal.1 _).order) valid.cols.2
  refine ⟨legal.1,legal.2,o.left.side,l₁,r₂,⟨⟨_,rfl,left⟩,⟨_,rfl,right⟩⟩,
    ?_,?_,?_,valid.den,valid.hit,⟨_,west⟩,⟨_,east⟩⟩
  · exact ⟨_,Finmap.lookup_insert _,rfl,rfl,rfl,rfl,rfl,
      guard.point sub now.left.mem.1,guard.point sub now.left.mem.2,
      guard.point sub now.right.mem.1,guard.point sub now.right.mem.2⟩
  · intro v mv
    change v ∈ [o.leftSrc.point,l.point,r.point,o.rightSrc.point] at mv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mv
    rcases mv with rfl|rfl|rfl|rfl
    · exact pool _ _ now.left.mem.1
    · exact pool _ _ now.left.mem.2
    · exact pool _ _ now.right.mem.1
    exact pool _ _ now.right.mem.2
  exact fun _ p q => ⟨p,q,rfl,rfl,rfl,rfl,rfl,p,q⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
