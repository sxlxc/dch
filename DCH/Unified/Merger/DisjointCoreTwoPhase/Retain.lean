module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PackBranch
public import DCH.Unified.Merger.DisjointCoreTwoPhase.FusionHandoff
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter Wrapped Single)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete
open scoped Classical

variable {s : State} {z : SiteData} {p w : Word} {h d f : Heap}

structure Payload (f : Heap) (z : SiteData) : Prop where
  low : EndRows f z.lo
  high : EndRows f z.hi
  sub : Seed.Contains z.storage f
  closed : z.closed
  tree : ∃ c, fastSplitter.closed z.handle z.entries c z.splitterPhi z.storage ∧
    (z.handle = .nil ∨ Wrapped false Single z.handle z.entries c z.splitterPhi z.storage)

theorem Payload.tag (data : Payload f z) (inc : Seed.Contains f h) :
    ∃ t, TagAt h z.handle t ∧ t ≠ .scalar 2 := by
  obtain ⟨_,_,nil|⟨v,b,⟨i,ptr,_,eq⟩,_⟩⟩ := data.tree
  · exact ⟨.nil,.inl ⟨nil,rfl⟩,by simp⟩
  have read : z.storage.lookup i = some (SplitterFast.snap v false) := by
    rw [eq];exact Finmap.lookup_insert _
  exact ⟨.scalar 1,.inr ⟨i,_,ptr,inc _ _ (data.sub _ _ read),rfl⟩,by norm_num⟩

theorem Payload.clean (data : Payload f z) (off : z.addr ∉ f) :
    Clean (f.insert z.addr (siteRow z p w)) z := by
  have sub := Divide.include_insert off (siteRow z p w)
  obtain ⟨c,tree,_⟩ := data.tree
  exact ⟨⟨_,_,Finmap.lookup_insert _⟩,sub _ _ data.low.1,sub _ _ data.high.1,
    fun l m => sub _ _ (m.elim (data.low.2 l) (data.high.2 l)),
    fun _ _ lk => sub _ _ (data.sub _ _ lk),data.closed,c,tree⟩

theorem retain_runs (cur : saved s (arg 3) = .ptr z.addr) (zero : saved s (arg 9) = .nil)
    (head : s.heap.lookup z.addr = some (siteRow z p w)) (data : Payload f z)
    (sub : Seed.Contains f s.heap) :
    ∃ t, packBody.Runs s t 88 s.size ∧ t.size = s.size ∧
      t.heap = s.heap.insert z.addr (siteRow z p (saved s (cell 31))) ∧
      saved t (arg 3) = w ∧ saved t (cell 31) = .ptr z.addr ∧
      ∀ i, i ≠ arg 3 → i ≠ cell 31 → saved t i = saved s i := by
  obtain ⟨tag,read,diff⟩ := data.tag sub
  let u := view s z.handle tag
  have test : u.reg (port 1) ≠ u.reg (port 2) := by simp +decide [u,view,Store.put,diff]
  let t : State := ⟨(((u.put (port 0) (.ptr z.addr)).put (slot (arg 3)) w).put
    (slot (cell 31)) (.ptr z.addr)).reg,s.heap.insert z.addr (siteRow z p (saved s (cell 31)))⟩
  have pos : u.reg (slot (arg 3)) = .ptr z.addr := (congrFun (view_saved ..) _).trans cur
  have old : u.reg (slot (cell 31)) = saved s (cell 31) := congrFun (view_saved ..) _
  have row : Function.update (siteRow z p w) 1 (saved s (cell 31)) =
      siteRow z p (saved s (cell 31)) := by funext i;fin_cases i <;> rfl
  have link : siteRow z p w .nil .nil .nil 1 = w := rfl
  have ev : retain.exec u = some t := by
    have lk : u.heap.lookup z.addr = some (siteRow z p w) := head
    simp +decide [retain,Step.seqList,Step.exec,pos,Store.put,lk,link,slots_ne (by decide : (cell 31).val ≠ (arg 3).val),old,row,t]
    rfl
  have two : (retain.toRoutine (port 27)).Runs u t 7 u.size := (Step.sound _ _ ev).1
  have step := regular_runs cur zero head read (t:=t) (k:=8)
    ((ifEq_false test two).mono le_rfl (max_le le_rfl le_rfl))
  refine ⟨t,step.mono (by decide) le_rfl,?_,rfl,?_,Function.update_self ..,?_⟩
  · change (s.heap.insert z.addr _).keys.card = s.heap.keys.card
    rw [keys_insert_eq,Finset.insert_eq_of_mem (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some head))]
  · exact (Function.update_of_ne (slots_ne (by decide : (arg 3).val ≠ (cell 31).val)) ..).trans
      (Function.update_self ..)
  intro i a b
  simp only [reg_saved,t,Store.put,Function.update_of_ne (slots_ne (fun e => b (Fin.ext e))),
    Function.update_of_ne (slots_ne (fun e => a (Fin.ext e))),Function.update_of_ne (apart _ _)]
  exact congrFun (view_saved ..) _

end DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
