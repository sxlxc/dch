module
public import DCH.Unified.Merger.DisjointCore.Graph
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

namespace Relink
open FingerTree24Mut (Step)
open TieBookWrapper (Mem Micro Code)
open MergerReplace.Search (atAddr model)
open TaggedBridgeSearch

def Thread (g : Heap) : List ℕ → List ℕ → Prop
  | [], [] => True
  | l::ls, a::ads => (∃ r, g.lookup a = some r ∧ r 7 = .ptr l ∧ r 4 = front ads) ∧
    Thread g ls ads
  | _,_ => False

variable {ls ads : List ℕ} {h g : Heap}

theorem threadOfReads (len : ls.length = ads.length)
    (rows : ∀ i (hi : i < ads.length), ∃ r, g.lookup ads[i] = some r ∧
      r 7 = .ptr (atAddr ls i) ∧ r 4 = next ads i) : Thread g ls ads := by
  induction ads generalizing ls with
  | nil => simp only [List.length_nil,List.length_eq_zero_iff] at len; subst ls; trivial
  | cons a ads ih =>
    cases ls with
    | nil => simp at len
    | cons l ls =>
      have eq : next (a::ads) 0 = front ads := by cases ads <;> rfl
      obtain ⟨r,lk,back,fw⟩ := rows 0 (by simp)
      exact ⟨⟨_,lk,back,fw.trans eq⟩,ih (Nat.succ.inj len) fun i hi =>
        rows (i+1) (by simpa using hi)⟩

theorem ofTagged {xs : List PerturbCmp.TaggedPoint}
    (rep : PtrChainTagged g (atAddr ads) (fun i => .ptr (atAddr ls i))
      ⟨model xs,fun _ _ => none⟩) (la : ads.length = xs.length) (ll : ls.length = xs.length) :
    Thread g ls ads := by
  apply threadOfReads (ll.trans la.symm)
  intro i hi
  have lk := rep.nodeRow i (show i < xs.length by omega)
  rw [show atAddr ads i = ads[i] by simp [atAddr,hi]] at lk
  refine ⟨_,lk,rfl,?_⟩
  change (if i+1 = xs.length then Word.nil else .ptr (atAddr ads (i+1))) = _
  by_cases e : i+1 = xs.length
  · simp [e,next,← la,optPtr]
  have l : i+1 < ads.length := by omega
  simp [e,atAddr,next,l,optPtr]

def step : Micro := .seqList [.read 0 7 1,.write 1 5 0,.read 0 4 0]
def loop : Code := repeatWhileNeq 0 8 8 (step.toRoutine 8)

def Installed (h k : Heap) (ls ads : List ℕ) :=
  k.keys = h.keys ∧ (∀ i ∉ ls, k.lookup i = h.lookup i) ∧
    List.Forall₂ (fun l a => ∃ r, h.lookup l = some r ∧
      k.lookup l = some (Function.update r 5 (.ptr a))) ls ads

private theorem impMem {P Q : ℕ → ℕ → Prop} (rel : List.Forall₂ P ls ads)
    (f : ∀ i j, i ∈ ls → P i j → Q i j) : List.Forall₂ Q ls ads := by
  induction rel with
  | nil => exact .nil
  | cons first _ ih =>
    exact .cons (f _ _ List.mem_cons_self first) (ih (fun i j m => f i j (.tail _ m)))

theorem run (s : Mem) (path : Thread g ls ads) (nd : ls.Nodup)
    (live : ∀ i ∈ ls, i ∈ h) (heap : s.heap = h ∪ g) (sep : h.Disjoint g)
    (cur : s.reg 0 = front ads) (nil : s.reg 8 = .nil) :
    ∃ t k, loop.Runs s t (7*ls.length+1) s.size ∧ t.heap = k ∪ g ∧
      Installed h k ls ads ∧ t.reg 10 = s.reg 10 := by
  induction ls generalizing s ads h with
  | nil =>
    cases ads with
    | nil => exact ⟨s,h,whileNeq_done (cur.trans nil.symm),heap,⟨rfl,fun _ _ => rfl,.nil⟩,rfl⟩
    | cons => contradiction
  | cons l ls ih =>
    cases ads with
    | nil => contradiction
    | cons a ads =>
      obtain ⟨⟨r,lk,back,fw⟩,rest⟩ := path
      obtain ⟨fr,uniq⟩ := List.nodup_cons.mp nd
      obtain ⟨u,lu⟩ := Finmap.mem_iff.mp (live l List.mem_cons_self)
      have ne : a ≠ l := fun e => sep _ (live l List.mem_cons_self)
        (e ▸ Finmap.mem_of_lookup_eq_some lk)
      let k := h.insert l (Function.update u 5 (.ptr a))
      let z : Mem := ⟨((s.put 1 (.ptr l)).put 0 (front ads)).reg,k ∪ g⟩
      have rd : s.heap.lookup a = some r := by rw [heap];exact rightRead sep lk
      have rl : s.heap.lookup l = some u := by rw [heap];exact leftRead lu
      change s.reg 0 = .ptr a at cur
      have ev : step.exec s = some z := by
        simp +decide [step,Step.seqList,Step.exec,Store.put,z,cur,rd,back,rl,
          Finmap.lookup_insert_of_ne _ ne,fw,k]
        rw [heap,Finmap.insert_union]
      have one : (step.toRoutine 8).Runs s z 5 s.size := (Step.sound _ _ ev).1
      have keys : k.keys = h.keys := by
        unfold k
        rw [keys_insert_eq,Finset.insert_eq_of_mem (Finmap.mem_keys.mpr
          (live l List.mem_cons_self))]
      obtain ⟨t,b,go,out,⟨kb,keep,inst⟩,save⟩ := ih z rest uniq
        (fun i m => Finmap.mem_insert.mpr (.inr (live _ (.tail _ m)))) rfl
        (TieBookWrapper.sepKeys keys sep) (by simp [z,Store.put]) (by simp +decide [z,Store.put,nil])
      have sz := one.output_size
      refine ⟨t,b,(whileNeq_step (by simp [cur,nil]) one go).mono (by simp;omega) (by omega),
        out,⟨kb.trans keys,?_,.cons ⟨u,lu,(keep l fr).trans (Finmap.lookup_insert _)⟩ ?_⟩,
        by simpa +decide [z,Store.put] using save⟩
      · intro i m
        obtain ⟨e,n⟩ := not_or.mp (mt List.mem_cons.mpr m)
        exact (keep _ n).trans (Finmap.lookup_insert_of_ne _ e)
      apply impMem inst
      rintro i _ m ⟨v,lk',back'⟩
      have neq : i ≠ l := fun e => fr (e ▸ m)
      exact ⟨v,(Finmap.lookup_insert_of_ne _ neq).symm.trans lk',back'⟩

end Relink

end DCH.Unified.Merger.DisjointCore
