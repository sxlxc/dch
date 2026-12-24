module

public import DCH.Hull.ChartIndex
public import DCH.Hull.ChartContactAgreement
public import DCH.Parametric.MutableEpochQueries
import Mathlib.Tactic

/-! Use exactly the mutable resident headers maintained by the native
secondary edits. The outer directory has already followed field one,
so the remaining load obtains the tree root from field zero. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex
open PointerMachine Parametric Incremental
open Parametric.SecondaryHeader Incremental.NeighborPayload
open Incremental.ResidentBase (Image)
open Merger.Physical.BridgeCode (Script Atom)
open scoped Classical

def treeQuery (cmd : Columns.TreeMachine.Code) : Routine 16 4 :=
  .seq 15 ((Merger.Physical.BridgeCode.load 0 0 0).code 15) (MutableQueries.lookup cmd)

private theorem treeQuery_runs {cmd s u i a v k}
    (ok : ReadAt s.heap i a v) (ptr : s.reg 0=.ptr a)
    (go : (MutableQueries.lookup cmd).Runs (s.put 0 v.root) u k s.size) :
    (treeQuery cmd).Runs s u (k+2) s.size := by
  obtain ⟨_,row,_,_,rd,rt⟩ := ok.links
  have fetch : (Merger.Physical.BridgeCode.load 0 0 0).exec s=some (s.put 0 v.root) := by
    simp [Merger.Physical.BridgeCode.load,Script.exec,Atom.exec,ptr,rd,rt]
  exact (Routine.seq_runs 15 ((Merger.Physical.BridgeCode.load 0 0 0).sound 15 fetch).1 go).mono
    (by change 1+1+k≤_;omega) (max_self _).le

def mutablePrice := 3*MutableQueries.rate timeTest + 4*MutableQueries.rate (endpointTest true) + 2

def mutableBase : Index baseHeap where
  kv := 13
  kc := 13
  vertical := treeQuery timeTest
  contact := treeQuery (endpointTest true)
  price := mutablePrice
  positive := by decide
  At h w _ B := ∃ i a v, w=.ptr a ∧ ReadAt h i a v ∧ v.points=B
  mono := by
    rintro h k w b B ⟨i,a,v,ptr,ok,pts⟩ keep
    refine ⟨i,a,v,ptr,ok.mono ?_,pts⟩
    intro j hj
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp hj
    exact (keep j row rd).trans rd.symm
  vertical_runs := by
    rintro b B n s q valid ⟨i,a,v,ptr,ok,rfl⟩ num den
    obtain ⟨u,ans,go,rest⟩ := MutableQueries.vertical_runs (s.put 0 v.root) ok.index
      (by simp [Store.put,Image.root]) q (by exact num) (by exact den)
    have lg := Rebuild.logBudget_mono (show v.points.card≤n from valid.2.2.2.1)
    have pos : 1≤logBudget n := Nat.le_add_right 1 _
    refine ⟨u,ans,(treeQuery_runs ok ptr go).mono ?_ (Nat.le_add_right ..),rest⟩
    have cap := Nat.mul_le_mul_left (MutableQueries.rate timeTest)
      (show 2*logBudget v.points.card+1≤3*logBudget n by omega)
    unfold mutablePrice
    nlinarith only [cap,pos,Nat.zero_le (MutableQueries.rate (endpointTest true)*logBudget n)]
  contact_runs := by
    rintro b B n s q valid ⟨i,a,v,ptr,ok,rfl⟩ x y
    obtain ⟨u,go,heap,out⟩ := MutableQueries.contact_path (s.put 0 v.root) ok.index
      (by simp [Store.put,Image.root]) q (by exact x) (by exact y)
    have run := treeQuery_runs ok ptr go
    have model : Incremental.Rep b.chain v.points := valid.2.2.2.2.1
    have agree := ok.index.geometry.contact_agrees model q
    have compare := ok.index.geometry.contact_time_compare model q
    rw [agree] at out
    refine ⟨u,run.mono ?_ le_rfl,heap,out⟩
    change _ ≤ mutablePrice * ((Incremental.contact b.chain q).time+1)
    unfold mutablePrice
    nlinarith only [Nat.mul_le_mul_left (MutableQueries.rate (endpointTest true)) compare,
      Nat.zero_le (MutableQueries.rate timeTest),Nat.zero_le (MutableQueries.rate (endpointTest true)),
      Nat.zero_le (MutableQueries.rate timeTest*(Incremental.contact b.chain q).time),
      Nat.zero_le (Incremental.contact b.chain q).time]

/-- The physical model may have a different insertion order and tree shape.
Only equality of the represented set is required at each resident. -/
theorem mutable_link {h i a v n} (ok : At h i a v n) (b : Base) :
    ∃ hdr, (Arena.project h).lookup i=some hdr ∧
      mutableBase.At (Arena.project h) (hdr 1) b v.points := by
  obtain ⟨hdr,_,rd,link,_⟩ := ok.readable.links
  exact ⟨hdr,rd,i,a,v,link,ok.readable,rfl⟩

theorem mutable_stored {h i a v n} (ok : At h i a v n) :
    baseHeap.rep (SecondaryEpoch.model v) v.points n ∧
    ∃ hdr, (Arena.project h).lookup i=some hdr ∧
      mutableBase.At (Arena.project h) (hdr 1) (SecondaryEpoch.model v) v.points := by
  exact ⟨SecondaryEpoch.represented ok,mutable_link ok _⟩

open IntervalTree IntervalTree.Sentinels.Symbolic

/-- The abstract representation and historical capacity of each physical
resident follow from the tagged epoch. Maintenance needs to track only
its current live set, directory link and recursive index. -/
theorem Layer.of_nodes {H D} {hp : Parametric.Heap H D} {X : Index hp}
    {j S tag epoch h root addr}
    (geom : QueryRep j hp.toVerticalHeap S tag epoch)
    (dir : Directory addr h root (RecordKeys.Root.named tag epoch.tree.root))
    (res : ℕ → Finset Point) (stored : ∀ i∈epoch.tree.root.nodes,
      res (addr i)=BucketMemory.contents epoch.db i ∧
      ∃ hdr, h.lookup (addr i)=some hdr ∧ X.At h (hdr 1) (epoch.db.heaps i).heap (res (addr i))) :
    Layer X j epoch tag h root := by
  refine ⟨addr,res,dir,?_⟩
  intro i hi
  have active : i∈epoch.tree.root.nodes := by
    rw [←BaseQuerySnapshot.root_names tag]
    rcases hi with ⟨x,path⟩ | ⟨q,path⟩
    · exact BaseQuerySnapshot.path_nodes _ x _ path
    · exact BaseQuerySnapshot.visit_nodes _ _ q _ path
  obtain ⟨same,idx⟩ := stored i active
  obtain ⟨n,cap,rep⟩ := BaseQuerySnapshot.resident_rep geom i active
  exact ⟨n,cap,same.symm ▸ rep,idx⟩

/-- The first bootstrap accepts the existing six-field mutable resident
invariant directly. The abstract and physical tree shapes are independent. -/
theorem Layer.of_residents {j S tag epoch h root addr image}
    (geom : QueryRep j baseHeap.toVerticalHeap S tag epoch)
    (dir : Directory addr (Arena.project h) root (RecordKeys.Root.named tag epoch.tree.root))
    (slots : SecondaryEpoch.Residents h epoch addr image) :
    Layer mutableBase j epoch tag (Arena.project h) root := by
  apply Layer.of_nodes geom dir (fun i => (image i).points)
  intro i active
  obtain ⟨a,n,old,points⟩ := slots i active
  exact ⟨points,mutable_link old _⟩

end DCH.Primal.Physical.ChartIndex
