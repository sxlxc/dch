module

public import DCH.JoinDelete.LocatorStack
import Mathlib.Tactic

/-! Retire an obsolete suffix of a point's occurrence stack. A public
deletion can retire the whole stack by supplying the base as anchor.
An extractor move keeps all higher levels and frees only the old lower
levels after their continuations have been consumed. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.LocatorStack
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger.Physical SourceSplice
open ExtractorMove (Local)
open scoped Classical

def cut : Fragment := .straight [.clear 1,.read 0 5 2,.put ⟨0,5,1⟩,.copy 2 0]
def freeAlong (f : Fin 9) : Fragment := .straight [.copy 0 2,.read 0 f 0,.release 2]
def walkAlong (f : Fin 9) := (freeAlong f).repeatUntil 0 1
def freeOne := freeAlong 5
def loop := walkAlong 5
def retire : Routine 10 9 := .seq 0 ⟨cut.length,cut.first,cut.code⟩ ⟨loop.length,loop.first,loop.code⟩

theorem walkAlong_runs (f : Fin 9) (xs : List ℕ) (m : Memory) (links : Links m.heap f xs .nil) (nd : xs.Nodup)
    (pos : m.regs 0=nextAt xs .nil) (zero : m.regs 1=.nil) :
    ∃ n, (walkAlong f).Runs m n (6*xs.length+1) m.heap.keys.card ∧ n.heap=Reclaim.erased m.heap xs := by
  induction xs generalizing m with
  | nil => exact ⟨m,Fragment.empty (freeAlong f) 0 1 m (pos.trans zero.symm),rfl⟩
  | cons a xs ih =>
    obtain ⟨row,lk,next⟩ := fetch links.1
    let z : Memory := ⟨Function.update (Function.update m.regs 2 (.ptr a)) 0 (nextAt xs .nil),m.heap.erase a⟩
    have atA : m.regs 0=.ptr a := pos
    have live : a∈m.heap := Finmap.mem_of_lookup_eq_some lk
    have body : runOps m [.copy 0 2,.read 0 f 0,.release 2]=some z := by
      simp [runOps,Op.apply,atA,lk,next,live,z,Function.update]
    have tick : (freeAlong f).Runs m z 4 m.heap.keys.card := by simpa [freeAlong,Op.allocations] using Fragment.straight_run body
    have tail : Links z.heap f xs .nil := links.2.copy fun x hx => by
      have ne : x≠a := fun e => (List.nodup_cons.mp nd).1 (e ▸ hx)
      simp [z,FingerTree.Code.read,Finmap.lookup_erase_ne ne]
    obtain ⟨n,go,erased⟩ := ih z tail (List.nodup_cons.mp nd).2 (by simp [z]) (by simp [z,Function.update,zero])
    have shrink : z.heap.keys.card≤m.heap.keys.card := by simp [z,Finmap.keys_erase,Finset.card_erase_le]
    refine ⟨n,(Fragment.again (freeAlong f) 0 1 (by simp [atA,zero]) tick go).weaken ?_ (by simp [shrink]),erased⟩
    simp;omega

/-- The mutable input is only the address of the last retained occurrence
(or the point base when none is retained). Both directions of the resulting
stack remain valid. The deleted suffix is the entire released footprint. -/
theorem retire_runs (m : Local) (base : ℕ) (keep removed : List ℕ)
    (stack : Stack m.heap base (keep++removed)) (pos : m.reg 0=.ptr (keep.getLast?.getD base)) :
    let anchor := keep.getLast?.getD base
    ∃ n, retire.Runs m n (6*removed.length+7) m.size ∧ Stack n.heap base keep ∧
      n.heap=Reclaim.erased (setField m.heap anchor 5 .nil) removed ∧
      n.heap.keys=m.heap.keys \ removed.toFinset ∧ n.size+removed.length=m.size ∧
      (∀ i,i≠anchor → i∉removed → n.heap.lookup i=m.heap.lookup i) := by
  dsimp only
  let anchor := keep.getLast?.getD base
  obtain ⟨front,prefix_⟩ := split_guard base keep
  change base::keep=front++[anchor] at prefix_
  have shape : base::(keep++removed)=front++anchor::removed := by
    calc base::(keep++removed) = (base::keep)++removed := rfl
         _ = _ := by rw [prefix_];simp
  have all_ : Links m.heap 5 (front++anchor::removed) .nil := shape ▸ stack.down
  obtain ⟨links,atAnchor,rest⟩ := (links_append front (anchor::removed) .nil).mp all_
  have clean : (front++anchor::removed).Nodup := shape ▸ stack.unique
  have nd := List.nodup_append.mp clean
  have out := (List.nodup_cons.mp nd.2.1).1
  have different {i} (hi : i∈front) : i≠anchor := fun e => nd.2.2 _ hi _ List.mem_cons_self e
  have away {i} (hi : i∈front) : i∉removed := fun hr => nd.2.2 _ hi _ (.tail _ hr) rfl
  obtain ⟨row,lk,ptr⟩ := fetch atAnchor
  have alive : anchor∈m.heap.keys := Finmap.mem_of_lookup_eq_some lk
  let raw : Memory := ⟨m.reg,m.heap⟩
  let h := setField m.heap anchor 5 .nil
  let z : Memory := ⟨Function.update (Function.update (Function.update m.reg 1 .nil) 2 (nextAt removed .nil)) 0
    (nextAt removed .nil),h⟩
  have go : runOps raw [.clear 1,.read 0 5 2,.put ⟨0,5,1⟩,.copy 2 0]=some z := by
    simp [raw,runOps,Op.apply,change,pos,show keep.getLast?.getD base=anchor from rfl,lk,ptr,z,h,setField,Function.update]
  have init : cut.Runs raw z 5 m.size := by simpa [cut,Op.allocations,raw,Store.size] using Fragment.straight_run go
  have rs : Links z.heap 5 removed .nil := rest.copy (fun i hi => SharedHandle.read_set_other _ _ _ _ _ _ (.inl (fun e => out (e ▸ hi))))
  obtain ⟨k,loopRun,erased⟩ := walkAlong_runs 5 removed z rs (List.nodup_cons.mp nd.2.1).2 (by simp [z]) (by simp [z,Function.update])
  let n : Local := ⟨k.regs,k.heap⟩
  have rz : z.heap.keys=m.heap.keys := set_keys ..
  have t : (⟨cut.length,cut.first,cut.code⟩ : Routine 10 9).Runs m ⟨z.regs,z.heap⟩ 5 m.size := ⟨cut.last,cut.halt,init⟩
  have s : (⟨loop.length,loop.first,loop.code⟩ : Routine 10 9).Runs ⟨z.regs,z.heap⟩ n (6*removed.length+1) z.heap.keys.card :=
    ⟨loop.last,loop.halt,loopRun⟩
  have frame {i} (no : i∉removed) : n.heap.lookup i=h.lookup i := by
    change k.heap.lookup i=_;rw [erased,Reclaim.erased,MergerOutput.erased_lookup,ite_eq_right no]
  have reads {i} (no : i∉removed) (f : Fin 9) : FingerTree.Code.read n.heap i f=
      if i=anchor ∧ f=5 then some .nil else FingerTree.Code.read m.heap i f := by
    rw [←set_read alive];unfold FingerTree.Code.read;rw [frame no]
  have oldUnique : ((base::keep)++removed).Nodup := stack.unique
  have keepAway {i} (mem : i∈keep) : i∉removed := fun hx => (List.nodup_append.mp oldUnique).2.2 _ (.tail _ mem) _ hx rfl
  have newStack : Stack n.heap base keep := by
    refine ⟨?_,?_,fun i hi => (by simpa [reads (keepAway hi) 0] using stack.bases i (List.mem_append_left _ hi)),(List.nodup_append.mp oldUnique).1⟩
    · rw [prefix_,links_append]
      exact ⟨links.copy (fun i hi => by simp [reads (away hi) 5,different hi]),by simp [Links,reads out 5,nextAt]⟩
    · have up : Links m.heap 4 (removed.reverse++keep.reverse) .nil := by simpa using stack.up
      exact ((links_append removed.reverse keep.reverse .nil).mp up).2.copy (fun i hi => by simp [reads (keepAway (List.mem_reverse.mp hi)) 4])
  have keys : n.heap.keys=m.heap.keys \ removed.toFinset := by
    change k.heap.keys=_;rw [erased,Reclaim.erase_keys,rz]
  have sub : removed.toFinset⊆m.heap.keys := by
    intro x hx; obtain ⟨_,yes,_⟩ := fetch (stack.bases x (List.mem_append_right _ (List.mem_toFinset.mp hx)))
    exact Finmap.mem_of_lookup_eq_some yes
  have len := List.toFinset_card_of_nodup (List.nodup_cons.mp nd.2.1).2
  refine ⟨n,(Routine.seq_runs 0 t s).mono (by omega) (by simp [rz,Store.size]),newStack,erased,keys,?_,?_⟩
  · simp only [Store.size,keys,Finset.card_sdiff_of_subset sub];have := Finset.card_le_card sub;omega
  · intro i ne no
    rw [frame no]
    unfold h setField
    change i≠anchor at ne
    simp [lk,Finmap.lookup_insert_of_ne _ ne]

end DCH.JoinDelete.Physical.LocatorStack
