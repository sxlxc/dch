module

public import DCH.Hull.ChartBucketFitRows
import Mathlib.Tactic

/-! A protected set of live secondary-image rows can be removed from
the navigation proof. The refresh primitive already supports arbitrary
finite exclusions. Retirement preserves the protected result. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Shield
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys
open BTree.Addressed.DirectoryMachine (Stored)
open PageEditMachine (Kept Ref)
open PageCollectMachine (items Indexed)
open NavigationCommit (ParentTip core)
open NavigationRepack (Resident)
open NavigationRenewal (Source sourceRows)
open NavigationRetirement (Owned Foreign)
open NavigationSpliceRepack (localKept hide projected)
open HierarchySeekMachine (Held)
open PairPage (mask mask_lookup)
open scoped Classical
variable {α : Type} {child childSlot : α→ℕ} {fb : Row} {tag : Point→ℕ}
    {r a root d side lo hi : ℕ} {old : List ℕ} {h k : Rows 6} {A : Finset ℕ}
    {st : Sentinels.Symbolic.RecordKeys.Store α}

def More (A : Finset ℕ) (old : List ℕ) := old++A.toList

theorem narrower {h : Rows F} (A : Finset ℕ) (xs : List ℕ) :
    NavigationSpliceRepack.Preserves (Arena.clearedRows h (More A xs)) (Arena.clearedRows h xs) := by
  intro j row rd
  rw [Arena.clearedRows_lookup] at rd ⊢
  split at rd
  · contradiction
  rename_i free
  exact (ite_eq_right (fun hit => free (List.mem_append_left _ hit))).trans rd

theorem disjoint {h : Rows F} (A : Finset ℕ) (xs : List ℕ) :
    NavigationSpliceRepack.Preserves (Arena.clearedRows h (More A xs)) (mask h A) := by
  intro j row rd
  rw [Arena.clearedRows_lookup] at rd
  split at rd
  · contradiction
  rename_i free
  rw [mask_lookup,ite_eq_right (fun hit => free (List.mem_append_right _ (Finset.mem_toList.mpr hit))),rd]

def Ordinary (child : α→ℕ) (h : Rows 4) (st : Sentinels.Symbolic.RecordKeys.Store α) (root : ℕ) :=
  Stored (fun v => child v.data) h (QueryPageMachine.directory st.dir) root

def Visible (child childSlot : α→ℕ) (fb : Row) (tag : Point→ℕ) (h : Rows 6)
    (r a : ℕ) (st : Sentinels.Symbolic.RecordKeys.Store α) (A : Finset ℕ) :=
  let data := mask (Arena.project (F:=4) h) A
  ∃root side lo hi,Held (Arena.project h) r 0 (.ptr root) ∧ Held (Arena.project h) a 3 (.ptr side) ∧
    Ordinary child data st root ∧ NavigationSidecar.At child childSlot fb tag data st side lo hi

theorem protect_after
    (frame : ∀i,i≠a → i∉old → k.lookup i=h.lookup i) :
    Kept (Arena.clearedRows (Arena.project h) (More A (a::old))) (mask (Arena.project k) A) := by
  intro j row rd
  rw [Arena.clearedRows_lookup] at rd
  split at rd
  · contradiction
  rename_i free
  simp only [More,List.mem_append,List.mem_cons,Finset.mem_toList,not_or] at free
  rw [mask_lookup,ite_eq_right free.2,Arena.project_lookup,frame j free.1.1 free.1.2,←Arena.project_lookup,rd]

theorem replay (child childSlot : α→ℕ) (s : NavigationReplay.Mem) (st : Sentinels.Symbolic.RecordKeys.Store α)
    (old : List ℕ) {fb tag image history}
    (base : SecondaryHeader.At s.heap r a image history) (owned : Owned s.heap a old)
    (private_ : Foreign old r a image) (resident : s.reg 45=.ptr r)
    (ptr : Held (Arena.project s.heap) r 0 (.ptr root)) (arity : s.reg 40=.scalar (st.arity:ℝ))
    (stored : Ordinary child (sourceRows s.heap a (More A old)) st root)
    (canon : NavigationTraversal.Canonical st.dir)
    (bounds : ∀e∈items st.dir,NavigationBuildMachine.Bounds child childSlot fb tag (sourceRows s.heap a (More A old)) e)
    (idx : Indexed id (sourceRows s.heap a old) (.tip (PageResidentMachine.item r st.dir)))
    (liveA : A⊆s.heap.keys) (above : ∀i∈More A (a::old),∃j∈s.heap.keys,j∉More A (a::old) ∧ i<j) :
    ∃ u time peak,NavigationReplay.program.Runs s u time peak ∧
      Visible child childSlot fb tag u.heap r a st A ∧
      (∀i,i≠a → i∉old → i∈s.heap.keys → u.heap.lookup i=s.heap.lookup i) := by
  obtain ⟨page,pr,_,_⟩ := base.ports
  obtain ⟨hdr,hr,_⟩ := base.header
  obtain ⟨view,located,key⟩ := ptr
  rw [Arena.project_lookup,pr] at located
  obtain rfl := Option.some.inj located
  have edge : page 0=.ptr root := key
  let m := ((s.put 0 (.ptr root)).put 41 .nil).put 44 .nil
  have prep : NavigationReplay.args.exec s=some m := by
    simp [NavigationReplay.args,Merger.Physical.BridgeCode.ops,Merger.Physical.BridgeCode.Script.exec,
      Merger.Physical.BridgeCode.Atom.exec,Assignment.eval,Store.put,m,resident,pr,edge]
  have live : (More A (a::old)).toFinset⊆s.heap.keys := by
    intro i mem
    rcases List.mem_append.mp (List.mem_toFinset.mp mem) with prev|protected_
    · rcases List.mem_cons.mp prev with rfl|in_
      · exact Finmap.mem_of_lookup_eq_some hr
      · exact owned.managed.live (List.mem_toFinset.mpr in_)
    · exact liveA (Finset.mem_toList.mp protected_)
  obtain ⟨b,ns,side,lo,hi,fresh_,left,right,dest,nav,managed,created,head,_,same,_⟩ :=
    NavigationProtectedRefresh.build_runs child childSlot (m.base (K:=1)) st (More A (a::old)) stored
      rfl arity canon bounds live above rfl rfl
  let t := b.extend (m.extra (K:=1) (R:=45))
  have build := NavigationProtectedRefresh.program.bank_runs (m.extra (K:=1) (R:=45)) fresh_
  rw [Store.extend_base] at build
  have stay {i} (hit : i∈s.heap.keys) : t.heap.lookup i=s.heap.lookup i := by
    obtain ⟨v,rd⟩ := Finmap.mem_iff.mp hit
    exact (same _ _ rd).trans rd.symm
  have prev := owned.move (stay (Finmap.mem_of_lookup_eq_some hr))
    (fun i mem => stay (owned.managed.live (List.mem_toFinset.mpr mem)))
  have current := NavigationRetirement.base_move base (stay (Finmap.mem_of_lookup_eq_some pr))
    (stay (Finmap.mem_of_lookup_eq_some hr)) (fun i mem => stay (base.state.live mem))
  have sep (i) (hit : i∈ns) : i∉old ∧ i≠a := by
    have member := List.mem_toFinset.mpr hit
    rw [created] at member
    have absent := (Finset.mem_sdiff.mp member).2
    exact ⟨fun bad => absent (owned.managed.live (List.mem_toFinset.mpr bad)),
      fun eq => absent (eq ▸ Finmap.mem_of_lookup_eq_some hr)⟩
  let slots := fun _ : ℕ => lo
  obtain ⟨u,finish,_,_,_,_,_,_,_,_,_,_,frame,_,_,installed⟩ :=
    NavigationRetirement.retire_runs child childSlot id slots t r st old ns current prev private_ managed sep
      (nav.mono (narrower A (a::old))) (idx.mono (NavigationReplay.pruned_mono (a::old) same))
      rfl resident dest left right head
  have run := Routine.seq_runs 0 (NavigationReplay.args.sound 0 prep).1 (Routine.seq_runs 0 build finish)
  have use := protect_after (A:=A) frame
  have same_ (i) (na : i≠a) (off : i∉old) (mem : i∈s.heap.keys) := (frame i na off).trans (stay mem)
  unfold Ordinary at stored
  exact ⟨u,_,_,run,⟨root,side,lo,hi,⟨_,LeafPage.data
    ((same_ _ base.distinct private_.1 (Finmap.mem_of_lookup_eq_some pr)).trans pr),edge⟩,installed,
    stored.mono (fun _ _ rd => use _ _ (NavigationReplay.pruned_mono (More A (a::old)) same _ _ rd)),nav.mono use⟩,same_⟩
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Shield
