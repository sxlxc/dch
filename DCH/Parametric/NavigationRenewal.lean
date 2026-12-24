module

public import DCH.Parametric.NavigationBlank
import Mathlib.Tactic

/-! Repeated replacement of a resident navigation arena. A temporary
high-address guard synchronizes fresh addresses in the local and full
heaps. The native program releases that guard after publication. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationRenewal
open PointerMachine HeapFrame Arena BTree BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open PageEditMachine (Kept)
open PageCollectMachine (Indexed items)
open NavigationRetirement (Owned Foreign)
open Incremental.ResidentBase (Image)
open scoped Classical

abbrev Mem := PointerMachine.Store 47 6

def program : Routine 47 6 := .seq 0 (blankPtr (R:=43) (F:=4) 46)
  (.seq 0 (NavigationReplay.program.bank 1) (freePtr (R:=43) (F:=4) 46))

/-- Only stable geometric and child data appear in the source directory.
The erased region is precisely the current navigation arena and its owner header. -/
def sourceRows (h : Rows 6) (a : ℕ) (old : List ℕ) := Arena.clearedRows (Arena.project (F:=4) h) (a::old)

theorem sourceRows_eq {h k : Rows 6} {a old ns}
    (outside : Arena.clearedRows k (a::ns)=Arena.clearedRows h (a::old)) : sourceRows k a ns=sourceRows h a old := by
  apply Finmap.ext_lookup;intro i
  have at_ := congrArg (Finmap.lookup i) outside
  rw [Arena.clearedRows_lookup,Arena.clearedRows_lookup] at at_
  simp only [sourceRows,Arena.clearedRows_lookup,Arena.project_lookup]
  split at at_ <;> split at at_ <;> simp_all

structure Source {α β : Type} (child childSlot : α→ℕ) (parent : β→ℕ) (fb : Row) (tag : Point→ℕ)
    (h : Rows 6) (node : β) (store : RecordKeys.Store α) (a root : ℕ) (old : List ℕ) : Prop where
  entry : HierarchySeekMachine.Held (Arena.project h) (parent node) 0 (.ptr root)
  ordinary : Stored (fun c => child c.data) (sourceRows h a old) (QueryPageMachine.directory store.dir) root
  canonical : NavigationTraversal.Canonical store.dir
  bounds : ∀e∈items store.dir,NavigationBuildMachine.Bounds child childSlot fb tag (sourceRows h a old) e
  indexed : Indexed parent (sourceRows h a old) (.tip (PageResidentMachine.item node store.dir))

theorem renew_runs {α β : Type} (child childSlot : α→ℕ) (parent parentSlot : β→ℕ)
    (s : Mem) (node : β) (store : RecordKeys.Store α) (old : List ℕ) {fb tag a image history root}
    (base : Parametric.SecondaryHeader.At s.heap (parent node) a image history) (owned : Owned s.heap a old)
    (private_ : Foreign old (parent node) a image) (resident : s.reg 45=.ptr (parent node))
    (arity : s.reg 40=.scalar (store.arity:ℝ)) (source : Source child childSlot parent fb tag s.heap node store a root old) :
    let n := NavigationTraversal.count store.dir
    ∃ u ns side lo hi, program.Runs s u (18*(236*n+117)+4*old.length+29) (s.size+5+6*n) ∧
      u.reg 0=.ptr lo ∧ u.reg 21=.ptr hi ∧ u.reg 22=.ptr side ∧ u.reg 45=.ptr (parent node) ∧
      NavigationSidecar.At child childSlot fb tag (Arena.project u.heap) store side lo hi ∧
      NavigationBuildMachine.Bounds parent (Function.update parentSlot node lo) fb tag (Arena.project u.heap) (PageResidentMachine.item node store.dir) ∧
      HierarchySeekMachine.Held (Arena.project u.heap) a 3 (.ptr side) ∧
      Owned u.heap a ns ∧ Parametric.SecondaryHeader.At u.heap (parent node) a image history ∧ Foreign ns (parent node) a image ∧
      Source child childSlot parent fb tag u.heap node store a root ns ∧
      ns.toFinset=u.heap.keys\s.heap.keys ∧ ns.length≤4+6*n ∧ u.size+old.length=s.size+ns.length ∧
      (∀ i∈old,u.heap.lookup i=none) ∧ (∀i,i≠a → i∉old → i∈s.heap.keys → u.heap.lookup i=s.heap.lookup i) ∧
      Arena.clearedRows u.heap (a::ns)=Arena.clearedRows s.heap (a::old) := by
  let n := NavigationTraversal.count store.dir
  let guard := s.heap.keys.sup Nat.succ
  let pad : Mem := ⟨Function.update s.reg 46 (.ptr guard),s.heap.insert guard (fun _=>.nil)⟩
  let inp := pad.base (R:=46) (K:=1)
  have gt {i} (mem : i∈s.heap.keys) : i<guard := Finset.le_sup (f:=Nat.succ) mem
  have free : guard∉s.heap.keys := fun yes => Nat.lt_irrefl _ (gt yes)
  have padKeys : inp.heap.keys=insert guard s.heap.keys := by ext i;simp [inp,pad,Store.base,Finmap.mem_keys]
  have gz : guard∈inp.heap.keys := padKeys ▸ Finset.mem_insert_self ..
  have same {i} (mem : i∈s.heap.keys) : inp.heap.lookup i=s.heap.lookup i := Finmap.lookup_insert_of_ne _ (gt mem).ne
  have keep (i) (r) (rd : s.heap.lookup i=some r) : inp.heap.lookup i=some r := (same (Finmap.mem_of_lookup_eq_some rd)).trans rd
  obtain ⟨page,pr,_⟩ := base.ports
  obtain ⟨hdr,hr,_⟩ := base.header
  have pageLive := Finmap.mem_of_lookup_eq_some pr
  have hdrLive := Finmap.mem_of_lookup_eq_some hr
  have oldLive {i} (mem : i∈old) : i∈s.heap.keys := owned.managed.live (List.mem_toFinset.mpr mem)
  have live {i} (mem : i∈a::old) : i∈s.heap.keys := by rcases List.mem_cons.mp mem with rfl|x;exact hdrLive;exact oldLive x
  have apart : guard∉a::old := fun bad => free (live bad)
  have base' := NavigationRetirement.base_move base (same pageLive) (same hdrLive) (fun i mem => same (base.state.live mem))
  have owned' := owned.move (same hdrLive) (fun i hit => same (oldLive hit))
  obtain ⟨row,rd,edge⟩ := source.entry
  have project_at : (Arena.project inp.heap).lookup (parent node)=(Arena.project (F:=4) s.heap).lookup (parent node) := by
    simp only [Arena.project_lookup,same pageLive]
  have projection := NavigationReplay.pruned_mono (a::old) keep
  obtain ⟨m,ns,side,lo,hi,body,left,right,side_,res,nav,bounds,binding,managed,baseOut,keys,len,size,gone,frame,out⟩ :=
    NavigationReplay.replay_runs child childSlot parent parentSlot inp node store old base' owned' private_ resident
      ⟨row,project_at.trans rd,edge⟩ arity (source.ordinary.mono projection) source.canonical (fun e mem => (source.bounds e mem).mono projection)
      (source.indexed.mono projection) (fun _ mem => ⟨guard,gz,apart,gt (live mem)⟩)
  let b := m.extend (pad.extra (R:=46) (K:=1))
  let u : Mem := ⟨b.reg,b.heap.erase guard⟩
  have allocated {i} (mem : i∈ns) : i∉inp.heap.keys := (Finset.mem_sdiff.mp (keys ▸ List.mem_toFinset.mpr mem)).2
  have alien {i} (mem : i∈s.heap.keys) : i∉ns := fun hit => allocated hit (padKeys ▸ Finset.mem_insert_of_mem mem)
  have saved : b.heap.lookup guard=some (fun _=>Word.nil) := (frame guard (gt hdrLive).ne' (fun bad => free (oldLive bad)) gz).trans (Finmap.lookup_insert _)
  have gmem := Finmap.mem_of_lookup_eq_some saved
  have sref {i} (live_ : i∈s.heap.keys) : u.heap.lookup i=m.heap.lookup i := Finmap.lookup_erase_ne (gt live_).ne
  have nsref {i} (mem : i∈ns) : u.heap.lookup i=m.heap.lookup i :=
    Finmap.lookup_erase_ne (fun eq => allocated mem (eq ▸ gz))
  have indexed' := NavigationRetirement.base_move baseOut (sref pageLive) (sref hdrLive) (fun i mem => sref (base.state.live mem))
  have owner := managed.move (sref hdrLive) (fun i mem => nsref mem)
  have blank : NavigationBlank.Blank (Arena.project b.heap) guard := by
    simp only [NavigationBlank.Blank,Arena.project_lookup,saved,Option.map_some,Option.some.injEq]
    rfl
  have pub : NavigationSidecar.At child childSlot fb tag (Arena.project u.heap) store side lo hi := by
    rw [show u.heap=b.heap.erase guard from rfl,NavigationBlank.project_erase]
    exact NavigationBlank.sidecar blank nav
  have bd : NavigationBuildMachine.Bounds parent (Function.update parentSlot node lo) fb tag (Arena.project u.heap) (PageResidentMachine.item node store.dir) := by
    rw [show u.heap=b.heap.erase guard from rfl,NavigationBlank.project_erase]
    exact NavigationBlank.bounds blank bounds
  have publication : HierarchySeekMachine.Held (Arena.project u.heap) a 3 (.ptr side) := by
    obtain ⟨row,look,k⟩ := binding
    exact ⟨_,(by simpa only [Arena.project_lookup,sref hdrLive] using look),k⟩
  have sameFinal (i) (na : i≠a) (no : i∉old) (mem : i∈s.heap.keys) : u.heap.lookup i=s.heap.lookup i :=
    (sref mem).trans ((frame i na no (padKeys ▸ Finset.mem_insert_of_mem mem)).trans (same mem))
  have finalKeys : ns.toFinset=u.heap.keys\s.heap.keys := by
    rw [keys,padKeys];change _=(b.heap.erase guard).keys\_
    rw [Finmap.keys_erase];ext i;simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase];tauto
  have outside : Arena.clearedRows u.heap (a::ns)=Arena.clearedRows s.heap (a::old) := by
    apply Finmap.ext_lookup;intro i
    have at_ := congrArg (Finmap.lookup i) out
    rw [Arena.clearedRows_lookup,Arena.clearedRows_lookup] at at_ ⊢
    by_cases eq : i=guard
    · subst i
      have oldNone := Finmap.lookup_eq_none.mpr (fun (h : guard∈s.heap) => free (Finmap.mem_keys.mpr h))
      simp [u,oldNone]
    · rw [show u.heap.lookup i=m.heap.lookup i from Finmap.lookup_erase_ne eq]
      rw [show inp.heap.lookup i=s.heap.lookup i from Finmap.lookup_insert_of_ne _ eq] at at_
      exact at_
  have current : Source child childSlot parent fb tag u.heap node store a root ns := by
    have eq := sourceRows_eq outside
    refine ⟨⟨row,?_,edge⟩,eq ▸ source.ordinary,source.canonical,eq ▸ source.bounds,eq ▸ source.indexed⟩
    simpa only [Arena.project_lookup,sameFinal _ base.distinct private_.1 pageLive] using rd
  have run := NavigationReplay.program.bank_runs (pad.extra (R:=46) (K:=1)) body
  change (NavigationReplay.program.bank 1).Runs ((pad.base (K:=1)).extend (pad.extra (R:=46) (K:=1))) b _ _ at run
  rw [Store.extend_base] at run
  have end_ := freePtr_runs (R:=43) (F:=4) b 46 (show b.reg 46=.ptr guard from rfl) (Finmap.mem_keys.mp gmem)
  have all_ := Routine.seq_runs 0 (blankPtr_runs (R:=43) (F:=4) s 46) (Routine.seq_runs 0 run end_)
  have padded : inp.size=s.size+1 := by change inp.heap.keys.card=s.heap.keys.card+1;rw [padKeys,Finset.card_insert_of_notMem free]
  have finalSize : u.size+1=m.size := by
    change (b.heap.erase guard).keys.card+1=b.heap.keys.card
    rw [Finmap.keys_erase,Finset.card_erase_of_mem gmem];have : 0<b.heap.keys.card := Finset.card_pos.mpr ⟨guard,gmem⟩;omega
  refine ⟨u,ns,side,lo,hi,all_.mono ?_ ?_,left,right,side_,res,pub,bd,publication,owner,indexed',
    ⟨alien pageLive,alien hdrLive,fun i mem => alien (base.state.live mem)⟩,current,finalKeys,len,?_,fun i mem => (sref (oldLive mem)).trans (gone i mem),sameFinal,outside⟩
  · change 1+1+(18*(236*n+117)+4*old.length+25+1+1)≤18*(236*n+117)+4*old.length+29;omega
  · change max (s.size+1) (max (inp.size+4+6*n) m.size)≤s.size+5+6*n
    change ns.length≤4+6*n at len;omega
  · omega

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationRenewal
