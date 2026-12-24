module
public import DCH.Unified.Merger.DisjointCore.ShadowProgram
public import DCH.Unified.Merger.DisjointCore.Graph
public import DCH.Unified.Merger.MergerCharges.Scaled
public import DCH.Unified.Merger.SymbolicApply
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open PerturbCmp
open MergerReplace (allowance)
open SplitterFast (fastSplitter)
open TieBookWrapper (volume)

/-- Space for fixed comparison scratch and the edit journal, including live cache addresses. -/
def predicateBank :=
  predRegs polyCmpX + predRegs polyOrient + predRegs polyMeetXVsPt +
  predRegs polyMeetYVsPt + predRegs polyMeetCmpX + predRegs polyMeetCmpY +
  predRegs polySideOfMeet + predRegs polyRayShadow + 8192

def spare := (allowance (predicateBank + PointerBridgeSearch.PtrRegs +
  SymbolicApply.ApplyRegs + SymbolicCreate.CreateRegs + CertRefine.Color.R)).val

def R_core := 35 + spare
theorem hregs : 10 ≤ R_core := by unfold R_core; omega

/-- Include both shadow tests and preserve the existing lower bound for clients. -/
def coreOracleCost := (allowance (MergerReplace.oracleCost + 6 + Shadow.cost)).val

theorem oracle_room : MergerReplace.oracleCost + 6 ≤ coreOracleCost :=
  (Nat.le_add_right _ _).trans (allowance _).property

theorem shadow_room : Shadow.cost ≤ coreOracleCost :=
  (Nat.le_add_left _ _).trans (allowance _).property

theorem coreOracleCost_le : MergerReplace.oracleCost ≤ coreOracleCost :=
  (Nat.le_add_right _ _).trans oracle_room

def rate_sp : ℕ := 1 + coreOracleCost
def I_walk : ℕ := (allowance (rate_sp * fastSplitter.C + coreOracleCost + 64)).val

theorem walk_room : rate_sp * fastSplitter.C + coreOracleCost + 64 ≤ I_walk :=
  (allowance _).property

theorem rate_sp_pos : 1 ≤ rate_sp := Nat.le_add_right _ _

theorem oracle_rate : 1 + coreOracleCost ≤ rate_sp := le_rfl

def treeRate := (allowance (rate_sp * fastSplitter.C + 43 + I_walk)).val

theorem treeRate_le : rate_sp * fastSplitter.C + 43 + I_walk ≤ treeRate :=
  (allowance _).property

def siteReserve (s : SiteData) : ℕ := rate_sp * s.splitterPhi + I_walk * s.inner.length
def archiveReserve (xs : List SiteData) : ℕ := (xs.map siteReserve).sum

def extra_core := 1 + (allowance (4096 * (MergerReplace.unitPrice + rate_sp * treeRate))).val
theorem extra_positive : 0 < extra_core := Nat.add_pos_left Nat.one_pos _

def slots (ss : List SiteData) := ss.length + (ss.map fun s => s.inner.length).sum
def spaceRate := 57 + (6 + fastSplitter.C)*256

def initRate := (allowance (4096 * (1 + fastSplitter.C + MergerReplace.unitPrice +
  (1 + MergerReplace.oracleCost) * treeRate))).val

def rates (a b c : ℕ) : {k : ℕ // 0 < k ∧ a ≤ k ∧ b ≤ k ∧ c ≤ k} :=
  ⟨1+a+b+c,by omega⟩

opaque bound : {k : ℕ // 0 < k ∧ core.rate+80 ≤ k ∧ spaceRate+1 ≤ k ∧ initRate+extra_core*41 ≤ k} :=
  rates _ _ _

def C_core := bound.val
theorem hC : 0 < C_core := bound.property.1

theorem priced_init {I : Inputs} {sel : Finset Point} {reserve work : ℕ}
    (pay : work + MergerReplace.potential I sel reserve ≤ initRate * volume I) :
    work + MergerCharges.priced extra_core I sel reserve ≤ C_core * volume I :=
  (MergerCharges.priced_create (extra:=extra_core) pay).trans
    (Nat.mul_le_mul_right _ bound.property.2.2.2)

theorem siteSize {s : SiteData} (len : s.keys.length = s.inner.length)
    (rep : ∃ c, fastSplitter.closed s.handle s.entries c s.splitterPhi s.storage) :
    s.ids.length ≤ (6 + fastSplitter.C)*(1+s.inner.length) := by
  obtain ⟨c,r⟩ := rep
  have le := fastSplitter.space r
  rw [SiteData.entries,List.length_zip,List.length_map,len,min_self] at le
  have opt (o : Option ℕ) : o.toList.length ≤ 1 := by cases o <;> simp
  have l := opt (s.lo.line.map Line.addr)
  have u := opt (s.hi.line.map Line.addr)
  have v := opt (s.owner.map OwnerRec.addr)
  simp only [SiteData.ids,List.length_append,List.length_cons,List.length_nil,
    Finset.length_toList,Nat.add_mul]
  omega

theorem archiveSize {ss : List SiteData}
    (ok : ∀ s ∈ ss, s.ids.length ≤ (6+fastSplitter.C)*(1+s.inner.length)) :
    (ss.flatMap SiteData.ids).length ≤ (6+fastSplitter.C)*slots ss := by
  induction ss with
  | nil => simp [slots]
  | cons s ss ih =>
    have a := ok s List.mem_cons_self
    have b := ih fun z m => ok z (.tail _ m)
    have eq : slots (s::ss) = 1+s.inner.length+slots ss := by
      simp only [slots,List.length_cons,List.map_cons,List.sum_cons]
      omega
    rw [eq,Nat.mul_add,List.flatMap_cons,List.length_append]
    exact Nat.add_le_add a b

private theorem totalSpace (n a b c k : ℕ) (src : a ≤ 8*n) (cut : b ≤ a)
    (budget : c ≤ (6+k)*(256*n)) (pos : 0 < n) :
    a+a+a+3*b+c+1 ≤ (57+(6+k)*256)*n := by
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

theorem Graph.space {x : Data} {r : ℕ} {h : Heap} {I : Inputs} (g : Graph x r h)
    (src : x.all.length ≤ 8*volume I)
    (cut : (x.cuts false ++ x.cuts true).length ≤ x.all.length)
    (count : slots x.both ≤ 256*volume I) : h.keys.card + volume I ≤ C_core*volume I := by
  have localSize (b) (s) (m : s ∈ x.archive b) : s.ids.length ≤
      (6+fastSplitter.C)*(1+s.inner.length) := by
    obtain ⟨_,len,rep,_⟩ := (g.resident b).trees s m
    exact siteSize len rep
  have budget := (archiveSize (ss:=x.both) (fun s m =>
    (List.mem_append.mp m).elim (localSize false s) (localSize true s))).trans
    (Nat.mul_le_mul_left _ count)
  apply le_trans _ (Nat.mul_le_mul_right (volume I) bound.property.2.2.1)
  rw [Nat.add_mul,Nat.one_mul]
  apply Nat.add_le_add_right
  rw [g.cover,List.toFinset_card_of_nodup g.unique]
  simp only [Data.ids,Cut.count,List.length_cons,List.length_append,List.length_map] at cut ⊢
  exact totalSpace _ _ _ _ fastSplitter.C src cut budget (by unfold volume; omega)

end DCH.Unified.Merger.DisjointCore
