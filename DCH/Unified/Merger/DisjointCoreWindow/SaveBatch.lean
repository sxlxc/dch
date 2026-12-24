module
public import DCH.Unified.Merger.DisjointCoreWindow.SavePair
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

open PerturbCmp

def unlessSeen (j : Fin 6) : List (Fin 6) → Step 35 10
  | [] => .ifEq (ownerPort j) 5 .skip (savePair j)
  | i::is => .ifEq (ownerPort j) (ownerPort i) .skip (unlessSeen j is)

def saveBatch : List (Fin 6) → Step 35 10
  | [] => .skip
  | j::js => .seq (saveBatch js) (unlessSeen j js)

variable {x : Data} {r : ℕ} {h g f : Heap} {tab : IncidentTable} {p : Params}
  {I : Inputs} {K : Finset Point} {u : Name} {s t : Wide} {lo v hi : Loc} {js : List (Fin 6)}

theorem unlessSeen_exec (s : Wide) (nil : s.reg 5 = .nil) (j : Fin 6) (js : List (Fin 6)) :
    (unlessSeen j js).exec s =
      if s.reg (ownerPort j) = .nil ∨ s.reg (ownerPort j) ∈ ownerWords s js
      then some s else (savePair j).exec s := by
  induction js with
  | nil => simp [unlessSeen,Step.exec,nil,ownerWords]
  | cons i is ih =>
    rw [unlessSeen,Step.exec,ih]
    change (if _ then some s else _) =
      if _ ∨ _ ∈ s.reg (ownerPort i) :: ownerWords s is then _ else _
    simp only [List.mem_cons]
    split_ifs <;> first | rfl | tauto

theorem saveBatch_exec (live : LiveGraph x r h g tab) (l : Logical x I K u)
    (sp : Split s.heap g f) (args : TapeArgs lo v hi s) (empty : s.reg 19 = .nil)
    (entries : ∀ j ∈ js, OwnerHeader x (s.reg (ownerPort j)) (s.reg (headerPort j)))
    (order : ∀ o ∈ owners x, ∀ d, Ordered p lo v hi o d) :
    ∃ t, ∃ os : List OwnerRec, (saveBatch js).exec s = some t ∧ TapeKeep s t ∧
      TapeState s.heap t (os.flatMap (pairCommands p lo v hi)) ∧ os.Nodup ∧
      ∀ o, o ∈ os ↔ o ∈ owners x ∧ Word.ptr o.addr ∈ ownerWords s js := by
  induction js with
  | nil =>
    exact ⟨s,[],rfl,fun _ _ => rfl,TapeState.empty s empty,by simp,by simp [ownerWords]⟩
  | cons j js ih =>
    obtain ⟨w,os,go,keep,st,nd,exactSet⟩ := ih (fun k m => entries k (.tail _ m))
    have eq : ownerWords w js = ownerWords s js := List.map_congr_left fun k _ => keep.port k
    rw [saveBatch,Step.exec,go,Option.bind_some,unlessSeen_exec w (args.move keep).nil,
      keep.port,eq]
    split
    next dup =>
      refine ⟨w,os,rfl,keep,st,nd,fun o => ?_⟩
      change _ ↔ _ ∧ _ ∈ s.reg (ownerPort j) :: ownerWords s js
      rw [exactSet,List.mem_cons]
      rcases dup with e|m
      · simp [e]
      grind
    next fresh =>
      obtain ⟨nonempty,new⟩ := not_or.mp fresh
      rcases entries j List.mem_cons_self with ⟨e,_⟩|⟨z,m,o,n,ptr,_⟩
      · exact (nonempty e).elim
      have mem : o ∈ owners x := List.mem_filterMap.mpr ⟨z,m,n⟩
      have lk := sp.read (liveOwner live m n).2.1
      obtain ⟨t,run,save,out⟩ := savePair_exec (args.move keep) ((keep.port j).trans ptr)
        lk st (order o mem)
      rw [ptr] at new
      refine ⟨t,o::os,run,keep.trans save,out,
        List.nodup_cons.mpr ⟨fun e => new ((exactSet o).mp e).2,nd⟩,fun q => ?_⟩
      change _ ↔ _ ∧ _ ∈ s.reg (ownerPort j) :: ownerWords s js
      rw [List.mem_cons,List.mem_cons,ptr,exactSet,Word.ptr.injEq]
      exact ⟨fun e => e.elim (fun h => h.symm ▸ ⟨mem,Or.inl rfl⟩)
        (fun a => ⟨a.1,Or.inr a.2⟩),fun ⟨k,e⟩ => e.imp
          (owner_injective live.graph l k mem) (fun h => ⟨k,h⟩)⟩

theorem batch_price : (saveBatch ports).cost = 297 ∧ (saveBatch ports).allocs = 12 := by decide

end DCH.Unified.Merger.DisjointCoreWindow
