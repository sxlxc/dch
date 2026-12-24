module

public import DCH.Parametric.NavigationRetirement
import Mathlib.Tactic

/-! Replace one resident's historical routing index and retire its
previous ownership list. The stable page and base headers survive,
and the new list is persisted for the following edit. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationReplay
open PointerMachine HeapFrame Arena BTree BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open PageEditMachine (Kept)
open PageCollectMachine (Indexed items)
open NavigationRetirement (Owned Foreign)
open Incremental.ResidentBase (Image)
open scoped Classical

abbrev Mem := PointerMachine.Store 46 6
abbrev Code := Script 46 6

def args : Code := ops [.read 45 0 0,.assignment (.clear 41),.assignment (.clear 44)]
def program := Routine.seq 0 (args.code 0) (.seq 0 (NavigationProtectedRefresh.program.bank 1) NavigationRetirement.program)

theorem pruned_mono {h m : Rows 6} (xs : List ℕ) (keep : ∀i r,h.lookup i=some r → m.lookup i=some r) :
    Kept (Arena.clearedRows (Arena.project h) xs) (Arena.clearedRows (Arena.project m) xs) := by
  intro i r hit
  rw [Arena.clearedRows_lookup] at hit ⊢
  split at hit <;> rename_i part
  · contradiction
  · rw [ite_eq_right part,Arena.project_lookup] at ⊢
    rw [Arena.project_lookup] at hit
    cases rd : h.lookup i with
    | none => simp [rd] at hit
    | some v => rw [keep _ _ rd];rwa [rd] at hit

/-- The output owns exactly the newly allocated navigation rows. The
old rows are absent and all foreign rows except the base header remain
bitwise equal. The public call starts at the stable resident and reads
its ordinary query root directly from its first field. -/
theorem replay_runs {α β : Type} (child childSlot : α→ℕ) (parent parentSlot : β→ℕ)
    (s : Mem) (node : β) (store : RecordKeys.Store α) (old : List ℕ) {fb tag a image history root}
    (base : Parametric.SecondaryHeader.At s.heap (parent node) a image history) (owned : Owned s.heap a old)
    (private_ : Foreign old (parent node) a image) (resident : s.reg 45=.ptr (parent node))
    (ptr : HierarchySeekMachine.Held (Arena.project s.heap) (parent node) 0 (.ptr root)) (arity : s.reg 40=.scalar (store.arity:ℝ))
    (stored : Stored (fun c => child c.data) (Arena.clearedRows (Arena.project s.heap) (a::old)) (QueryPageMachine.directory store.dir) root)
    (canon : NavigationTraversal.Canonical store.dir)
    (bounds : ∀e∈items store.dir,NavigationBuildMachine.Bounds child childSlot fb tag (Arena.clearedRows (Arena.project s.heap) (a::old)) e)
    (idx : Indexed parent (Arena.clearedRows (Arena.project s.heap) (a::old)) (.tip (PageResidentMachine.item node store.dir)))
    (above : ∀i∈a::old,∃j∈s.heap.keys,j∉a::old ∧ i<j) :
    let n := NavigationTraversal.count store.dir
    ∃ u ns side lo hi, program.Runs s u (18*(236*n+117)+4*old.length+25) (s.size+4+6*n) ∧
      u.reg 0=.ptr lo ∧ u.reg 21=.ptr hi ∧ u.reg 22=.ptr side ∧ u.reg 45=.ptr (parent node) ∧
      NavigationSidecar.At child childSlot fb tag (Arena.project u.heap) store side lo hi ∧
      NavigationBuildMachine.Bounds parent (Function.update parentSlot node lo) fb tag (Arena.project u.heap) (PageResidentMachine.item node store.dir) ∧
      HierarchySeekMachine.Held (Arena.project u.heap) a 3 (.ptr side) ∧
      Owned u.heap a ns ∧ Parametric.SecondaryHeader.At u.heap (parent node) a image history ∧
      ns.toFinset=u.heap.keys\s.heap.keys ∧ ns.length≤4+6*n ∧ u.size+old.length=s.size+ns.length ∧
      (∀ i∈old,u.heap.lookup i=none) ∧ (∀i,i≠a → i∉old → i∈s.heap.keys → u.heap.lookup i=s.heap.lookup i) ∧
      Arena.clearedRows u.heap (a::ns)=Arena.clearedRows s.heap (a::old) := by
  let n := NavigationTraversal.count store.dir
  obtain ⟨page,pr,_,_⟩ := base.ports
  obtain ⟨hdr,hr,_⟩ := base.header
  obtain ⟨view,located,key⟩ := ptr
  rw [Arena.project_lookup,pr] at located
  obtain rfl := Option.some.inj located
  have edge : page 0=.ptr root := key
  let m := ((s.put 0 (.ptr root)).put 41 .nil).put 44 .nil
  have prep : args.exec s=some m := by simp [args,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,m,resident,pr,edge]
  have live : (a::old).toFinset⊆s.heap.keys := by
    intro i mem
    rcases List.mem_cons.mp (List.mem_toFinset.mp mem) with rfl|in_
    · exact Finmap.mem_of_lookup_eq_some hr
    · exact owned.managed.live (List.mem_toFinset.mpr in_)
  obtain ⟨b,ns,side,lo,hi,fresh_,left,right,dest,nav,managed,created,head,_,same,sz⟩ :=
    NavigationProtectedRefresh.build_runs child childSlot (m.base (K:=1)) store (a::old) stored rfl arity canon bounds live above rfl rfl
  let t := b.extend (m.extra (K:=1) (R:=45))
  have build := NavigationProtectedRefresh.program.bank_runs (m.extra (K:=1) (R:=45)) fresh_
  rw [Store.extend_base] at build
  have stay {i} (hit : i∈s.heap.keys) : t.heap.lookup i=s.heap.lookup i := by
    obtain ⟨r,read⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hit)
    exact (same _ _ read).trans read.symm
  have prev : Owned t.heap a old := owned.move (stay (Finmap.mem_of_lookup_eq_some hr))
    (fun i mem => stay (owned.managed.live (List.mem_toFinset.mpr mem)))
  have current := NavigationRetirement.base_move base (stay (Finmap.mem_of_lookup_eq_some pr))
    (stay (Finmap.mem_of_lookup_eq_some hr)) (fun i mem => stay (base.state.live mem))
  have all_ : ns.toFinset=t.heap.keys\s.heap.keys := created
  have sep (i) (hit : i∈ns) : i∉old ∧ i≠a := by
    have member := List.mem_toFinset.mpr hit
    rw [all_] at member
    have absent := (Finset.mem_sdiff.mp member).2
    exact ⟨fun bad => absent (owned.managed.live (List.mem_toFinset.mpr bad)),fun eq => absent (eq ▸ Finmap.mem_of_lookup_eq_some hr)⟩
  let slots : β→ℕ := Function.update parentSlot node lo
  obtain ⟨u,finish,after,next,secondary,result,cached,finalLo,finalHi,finalSide,_,gone,frame,keys,reg45,installed⟩ :=
    NavigationRetirement.retire_runs child childSlot parent slots t node store old ns current prev private_ managed sep nav
      (idx.mono (pruned_mono (a::old) same)) (Function.update_self ..) resident dest left right head
  have run := Routine.seq_runs 0 (args.sound 0 prep).1 (Routine.seq_runs 0 build finish)
  have ts : t.size≤s.size+4+6*n := sz
  have incl : s.heap.keys⊆t.heap.keys := by
    intro i mem;obtain ⟨r,read⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp mem)
    exact Finmap.mem_of_lookup_eq_some (same i r read)
  have length : ns.length=t.size-s.size := by
    change ns.length=t.heap.keys.card-s.heap.keys.card
    rw [← List.toFinset_card_of_nodup managed.nodup,all_,Finset.card_sdiff_of_subset incl]
  have before : s.size≤t.size := Finset.card_le_card incl
  have ownedKeys : ns.toFinset=u.heap.keys\s.heap.keys := by
    rw [all_,keys];ext i
    simp only [Finset.mem_sdiff,List.mem_toFinset]
    have prior (hit : i∈old) := owned.managed.live (List.mem_toFinset.mpr hit)
    tauto
  refine ⟨u,ns,side,lo,hi,run.mono ?_ ?_,finalLo,finalHi,finalSide,reg45.trans resident,result,cached,installed,next,secondary,ownedKeys,?_,?_,gone,?_,?_⟩
  · change 6+1+(18*(236*n+117)+1+(4*old.length+17))≤18*(236*n+117)+4*old.length+25;omega
  · change max s.size (max (s.size+4+6*n) t.size)≤s.size+4+6*n;omega
  · change ns.length≤4+6*n;omega
  · omega
  · intro i ne untouched live
    exact (frame i ne untouched).trans (stay live)

  · apply Finmap.ext_lookup;intro i
    rw [Arena.clearedRows_lookup,Arena.clearedRows_lookup]
    by_cases eq : i=a
    · subst i;simp
    · simp only [List.mem_cons,eq,false_or]
      by_cases fresh : i∈ns
      · have hit := List.mem_toFinset.mpr fresh
        rw [ownedKeys,Finset.mem_sdiff] at hit
        have none_ := Finmap.lookup_eq_none.mpr (fun (m : i∈s.heap) => hit.2 (Finmap.mem_keys.mpr m))
        simp [fresh,none_]
      · by_cases dead : i∈old
        · simp [fresh,dead,gone i dead]
        · simp only [fresh,dead,↓reduceIte]
          by_cases member : i∈s.heap.keys
          · exact (frame i eq dead).trans (stay member)
          · have no : i∉u.heap.keys := fun yes => fresh (List.mem_toFinset.mp (ownedKeys ▸ Finset.mem_sdiff.mpr ⟨yes,member⟩))
            rw [Finmap.lookup_eq_none.mpr (fun h => no (Finmap.mem_keys.mpr h)),Finmap.lookup_eq_none.mpr (fun h => member (Finmap.mem_keys.mpr h))]

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationReplay
