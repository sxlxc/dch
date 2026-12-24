module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinLaunch
import Mathlib.Tactic

/-! Keep the old header list and the cache addresses in disjoint groups of registers. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init SpineBack
open DisjointCoreCreate.Bridge (Consecutive)
open TieBookWrapper (Heap Row Split)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace PinUndo
open PinCourse DisjointCoreBack.Hull
open FingerTree24Mut (Step)
open CertRefine.Seed (Contains)
variable {x : Data} {d : Bool} {a b u v : Loc} {c : Cut}
  {pre mid vs post raw : List Loc} {r : ℕ} {h : Heap}


variable {s g : Heap} {east : Bool} {next_ : Word}


variable {m n : Late} {i : Fin 24} {z : SiteData} {b₀ : Bool} {zs : List SiteData}
open TieBookWrapper (bit)
open ArchivePath


def keys (i : Fin 24) : List (Fin otherCount) := header i :: section_ i

theorem section_nd (i : Fin 24) : (section_ i).Nodup := by
  refine (List.nodup_finRange _).map (f:=part i) ?_
  intro j k e
  have eq : 24+35*i.val+j.val = 24+35*i.val+k.val := congrArg Fin.val e
  exact Fin.ext (by omega)

theorem keys_sep (i j : Fin 24) (ne : i ≠ j) (k : Fin otherCount) (mi : k ∈ keys i) (mj : k ∈ keys j) :
    False := by
  simp only [keys,List.mem_cons,section_,List.mem_map] at mi mj
  rcases mi with rfl|⟨a,_,rfl⟩ <;> rcases mj with eq|⟨b,_,eq⟩ <;>
    have ord := congrArg Fin.val eq <;> simp only [header,part] at ord <;> omega

def Collects (x : Data) (d : Bool) (r : Slot otherCount) (i : Fin 24) (t : Option SiteData) :=
  r (out (header i)) = optPtr (t.map SiteData.addr) ∧ ∃ vs, Gathered r (section_ i) vs ∧
    match t with
    | none => vs = []
    | some z => Covers x d z vs

def firstStep : Op otherCount := .ifEq 4 0 (.clear 1) choose

theorem first_run (a : Ready x d m.heap zs) (head : m.reg 4 = front (zs.map SiteData.addr))
    (side : m.reg 5 = bit d) (nil : m.reg 0 = .nil) :
    ∃ n vs, firstStep.exec m = some n ∧ Steady m n ∧
      (match zs.head? with
       | none => vs = []
       | some z => Covers x d z vs) ∧ n.reg 1 = Ends.first vs ∧ Path n.heap true vs := by
  cases zs with
  | nil =>
    change m.reg 4 = .nil at head
    refine ⟨m.put 1 .nil,[],by simp [firstStep,Step.exec,head,nil],
      ⟨rfl,fun _ ne _ _ => Function.update_of_ne ne ..⟩,rfl,by simp [Store.put,Ends.first,front],?_⟩
    intro _ _ _ e; simp at e
  | cons z zs =>
    change m.reg 4 = .ptr z.addr at head
    obtain ⟨_,_,run,ok,hit,pos,path⟩ := choose_runs a head side
    exact ⟨_,_,by simp [firstStep,Step.exec,head,nil,run],ok,hit,pos,path⟩

def storeNext (i : Fin 24) : Op otherCount := .seq (.copy 4 (out (header i)))
  (.ifEq 4 0 .skip (.read 4 9 4))

def Keep (m n : Late) (is : List (Fin 24)) :=
  n.heap = m.heap ∧ n.reg 0 = m.reg 0 ∧ n.reg 5 = m.reg 5 ∧
  ∀ k : Fin otherCount, (∀ j ∈ is, k ∉ keys j) → n.reg (out k) = m.reg (out k)

theorem storeNext_runs (i : Fin 24) (a : WindowQueue.Rows m.heap zs)
    (head : m.reg 4 = front (zs.map SiteData.addr)) (nil : m.reg 0 = .nil) :
    ∃ n, (storeNext i).exec m = some n ∧ n.heap = m.heap ∧
      n.reg 4 = front (zs.tail.map SiteData.addr) ∧
      n.reg (out (header i)) = optPtr (zs.head?.map SiteData.addr) ∧
      ∀ j : Reg otherCount, j ≠ 4 → j ≠ out (header i) → n.reg j = m.reg j := by
  have zero := out_off (header i) (k:=0) (by decide)
  have four := out_off (header i) (k:=4) (by decide)
  cases zs with
  | nil =>
    change m.reg 4 = .nil at head
    refine ⟨m.put (out (header i)) .nil,?_,rfl,?_,Function.update_self ..,?_⟩
    · simp [storeNext,Step.exec,head,Store.put,zero,four,nil]
    · exact (Function.update_of_ne four ..).trans head
    intro _ _ ne
    exact Function.update_of_ne ne ..
  | cons z zs =>
    change m.reg 4 = .ptr z.addr at head
    obtain ⟨_,_,lk,_⟩ := a.1
    let y := (m.put (out (header i)) (.ptr z.addr)).put 4 (front (zs.map SiteData.addr))
    refine ⟨y,?_,rfl,by simp [y,Store.put],?_,?_⟩
    · simp [storeNext,Step.exec,head,Store.put,zero,four,nil,lk,siteRow,y]
    · exact (Function.update_of_ne four.symm ..).trans (Function.update_self ..)
    intro j nj off; simp [y,Store.put,nj,off]

end PinUndo
end DCH.Unified.Merger.PhysMergerFinal.Finish
