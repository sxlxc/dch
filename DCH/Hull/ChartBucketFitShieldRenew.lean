module

public import DCH.Hull.ChartBucketFitShield
import Mathlib.Tactic

/-! Hide an arbitrary live image during the historical renewal.
The allocator guard used by the native procedure sits above every
hidden address, and its release cannot invalidate a typed route. -/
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

theorem Visible.erase (v : Visible child childSlot fb tag h r a st A)
    {g} (blank : h.lookup g=some (fun _ => .nil)) :
    Visible child childSlot fb tag (h.erase g) r a st A := by
  obtain ⟨root,side,lo,hi,⟨page,rd,ptr⟩,⟨head,hd,link⟩,stored,at_⟩ := v
  have absent : NavigationBlank.Blank (Arena.project h) g := LeafPage.data blank
  have ne {u p} (read : (Arena.project (F:=4) h).lookup u=some p) {i j} (tag : p i=.ptr j) : u≠g := by
    rintro rfl
    obtain rfl := Option.some.inj (read.symm.trans absent)
    cases tag
  have clear : PairPage.Plain (mask (Arena.project (F:=4) h) A) {g} := by
    intro j mem row hit
    obtain rfl := Finset.mem_singleton.mp mem
    have same := localKept _ A.toList _ _ hit
    obtain rfl := Option.some.inj (same.symm.trans absent)
    exact Or.inl ⟨rfl,rfl,rfl⟩
  have eq : mask (Arena.project (F:=4) (h.erase g)) A=mask (mask (Arena.project h) A) {g} := by
    apply Finmap.ext_lookup
    intro i
    by_cases same : i=g
    · subst i;simp [mask_lookup,NavigationBlank.project_erase]
    · simp [mask_lookup,NavigationBlank.project_erase,same,Finmap.lookup_erase_ne]
  unfold Visible
  rw [eq,NavigationBlank.project_erase]
  exact ⟨root,side,lo,hi,⟨_,(Finmap.lookup_erase_ne (ne rd ptr)).trans rd,ptr⟩,
    ⟨_,(Finmap.lookup_erase_ne (ne hd link)).trans hd,link⟩,clear.query stored,clear.side at_⟩

theorem renew (child childSlot : α→ℕ) (s : NavigationRenewal.Mem) (st : Sentinels.Symbolic.RecordKeys.Store α)
    (old : List ℕ) {fb tag image history}
    (base : SecondaryHeader.At s.heap r a image history) (owned : Owned s.heap a old)
    (private_ : Foreign old r a image) (resident : s.reg 45=.ptr r) (arity : s.reg 40=.scalar (st.arity:ℝ))
    (source : Source child childSlot id fb tag s.heap r st a root old)
    (stored : Ordinary child (sourceRows s.heap a (More A old)) st root)
    (bounds : ∀e∈items st.dir,NavigationBuildMachine.Bounds child childSlot fb tag (sourceRows s.heap a (More A old)) e)
    (liveA : A⊆s.heap.keys) :
    ∃u time peak,NavigationRenewal.program.Runs s u time peak ∧ Visible child childSlot fb tag u.heap r a st A := by
  let guard := s.heap.keys.sup Nat.succ
  let pad : NavigationRenewal.Mem := ⟨Function.update s.reg 46 (.ptr guard),s.heap.insert guard (fun _=>.nil)⟩
  let inp := pad.base (R:=46) (K:=1)
  have gt {i} (mem : i∈s.heap.keys) : i<guard := Finset.le_sup (f:=Nat.succ) mem
  have free : guard∉s.heap.keys := fun yes => Nat.lt_irrefl _ (gt yes)
  have padKeys : inp.heap.keys=Insert.insert guard s.heap.keys := by ext i;simp [inp,pad,Store.base,Finmap.mem_keys]
  have gz : guard∈inp.heap.keys := padKeys ▸ Finset.mem_insert_self ..
  have same {i} (mem : i∈s.heap.keys) : inp.heap.lookup i=s.heap.lookup i := Finmap.lookup_insert_of_ne _ (gt mem).ne
  have keep (i) (v) (rd : s.heap.lookup i=some v) := (same (Finmap.mem_of_lookup_eq_some rd)).trans rd
  obtain ⟨_,pr,_⟩ := base.ports
  obtain ⟨_,hr,_⟩ := base.header
  have hdrLive := Finmap.mem_of_lookup_eq_some hr
  have oldLive {i} (mem : i∈old) : i∈s.heap.keys := owned.managed.live (List.mem_toFinset.mpr mem)
  have live {i} (mem : i∈More A (a::old)) : i∈s.heap.keys := by
    simp only [More,List.mem_append,List.mem_cons,Finset.mem_toList] at mem
    rcases mem with (rfl|x)|x
    · exact hdrLive
    · exact oldLive x
    · exact liveA x
  have apart : guard∉More A (a::old) := fun bad => free (live bad)
  have base' := NavigationRetirement.base_move base (same (Finmap.mem_of_lookup_eq_some pr))
    (same hdrLive) (fun i mem => same (base.state.live mem))
  have owned' := owned.move (same hdrLive) (fun i hit => same (oldLive hit))
  have maskKeep := NavigationReplay.pruned_mono (More A (a::old)) keep
  unfold Ordinary at stored
  obtain ⟨m,_,_,body,look,frame⟩ := replay child childSlot inp st old base' owned' private_ resident
    (source.entry.mono (projected keep)) arity (stored.mono maskKeep) source.canonical
    (fun e mem => (bounds e mem).mono maskKeep) (source.indexed.mono (NavigationReplay.pruned_mono _ keep))
    (show A⊆inp.heap.keys by rw [padKeys];exact liveA.trans (Finset.subset_insert ..))
    (fun _ mem => ⟨guard,gz,apart,gt (live mem)⟩)
  let b := m.extend (pad.extra (R:=46) (K:=1))
  have saved : b.heap.lookup guard=some (fun _=>Word.nil) :=
    (frame guard (gt hdrLive).ne' (fun bad => free (oldLive bad)) gz).trans (Finmap.lookup_insert _)
  have run := NavigationReplay.program.bank_runs (pad.extra (R:=46) (K:=1)) body
  unfold inp at run
  rw [Store.extend_base] at run
  have end_ := Arena.freePtr_runs (R:=43) (F:=4) b 46 (show b.reg 46=.ptr guard from rfl)
    (Finmap.mem_of_lookup_eq_some saved)
  have all_ := Routine.seq_runs 0 (Arena.blankPtr_runs (R:=43) (F:=4) s 46) (Routine.seq_runs 0 run end_)
  exact ⟨_,_,_,all_,look.erase saved⟩
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Shield
