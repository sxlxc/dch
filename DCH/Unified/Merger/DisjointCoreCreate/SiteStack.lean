module
public import DCH.Unified.Merger.DisjointCoreCreate.SitePush
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open TieBookWrapper (Split emptySep leftRead rightRead)
namespace Archive

def firstId (ss : List SiteData) := (ss.map SiteData.addr).head?
def top (ss : List SiteData) := optPtr (firstId ss)

inductive Stack : Heap → Word → List SiteData → Prop
  | nil (p) : Stack ∅ p []
  | cons {g h p z ss} (block : Block z g) (tail : Stack h (.ptr z.addr) ss)
      (fresh : z.addr ∉ h) (sep : g.Disjoint (h.insert z.addr (siteRow z p (top ss)))) :
      Stack (g ∪ h.insert z.addr (siteRow z p (top ss))) p (z::ss)

variable {h g k f : Heap} {p q : Word} {ss : List SiteData} {z : SiteData}

theorem Stack.own (a : Stack h p ss) : sites.owns (top ss) h := by
  induction a with
  | nil => exact Chain.nil
  | cons block _ fresh sep ih =>
    exact Chain.cons (block.own _ _) ih fresh sep

theorem Stack.inv (a : Stack h p ss) : Inventory h (ss.flatMap SiteData.ids) := by
  induction a with
  | nil => constructor <;> simp
  | @cons g h p z ss block _ fresh sep ih =>
    have eq : z.ids = z.addr :: z.ids.tail := by simp [SiteData.ids]
    rw [List.flatMap_cons,eq]
    constructor
    · rw [Finmap.keys_union,block.inv.keys,keys_insert_eq,ih.keys]
      simp
    rw [rows_union_card sep,block.inv.count,
      keys_insert_card_of_notMem _ (fun m => fresh (Finmap.mem_keys.mp m)),ih.count]
    simp only [List.length_append,List.length_cons];omega

theorem Stack.head (a : Stack h .nil ss) (sp : Split k h f) : SiteHead k (top ss) := by
  cases a with
  | nil => exact .nil
  | cons _ _ _ sep => exact .cons (sp.read (rightRead sep (Finmap.lookup_insert _)))

theorem Stack.relink (a : Stack h p ss) (q : Word) :
    Stack (updField h (firstId ss) 0 q) q ss := by
  cases a with
  | nil => exact .nil _
  | @cons g k _ z ss block tail fresh sep =>
    have row : Function.update (siteRow z p (top ss)) 0 q = siteRow z q (top ss) := by
      funext i;fin_cases i <;> rfl
    have eq : updField (g ∪ k.insert z.addr (siteRow z p (top ss))) (firstId (z::ss)) 0 q =
        g ∪ k.insert z.addr (siteRow z q (top ss)) := by
      rw [rows_union_comm sep]
      have lk : (k.insert z.addr (siteRow z p (top ss)) ∪ g).lookup z.addr =
          some (siteRow z p (top ss)) := leftRead (Finmap.lookup_insert _)
      simp only [firstId,List.map_cons,List.head?_cons,updField,lk,row,Finmap.insert_union]
      rw [Finmap.insert_insert,rows_union_comm]
      rw [rows_disjoint_iff_keys,keys_insert_eq]
      rw [rows_disjoint_iff_keys,keys_insert_eq] at sep
      exact sep.symm
    rw [eq]
    apply Stack.cons block tail fresh
    rw [rows_disjoint_iff_keys,keys_insert_eq]
    rw [rows_disjoint_iff_keys,keys_insert_eq] at sep
    exact sep

end Archive
end DCH.Unified.Merger.DisjointCoreCreate
