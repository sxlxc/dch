module

public import DCH.Unified.Merger.PhysMergerImpl.ReplaceChain
public import DCH.Unified.Merger.PhysMergerImpl.Representation
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Link
open PointerBridgeSearch
open SymbolicBridgeSearch (SymSearchChain)


open MergerInit (source)

def sideHeader (side : Bool) (root : ℕ) (xs ys : List ℕ) :=
  if side then header root ys xs else header root xs ys

/-- Everything other than the edited search chain. Both sources in the
index still describe the state before the splice. -/
structure Rest (d : Directory) (dir : ℕ) (I : Inputs) (loc : LocatorTable)
    (phi : ℕ) (side : Bool) (xs : List ℕ) (g : Rows 10) : Prop where
  parts : ∃ i x u ys, IndexRep d i I loc phi x ∧
    Bypass.Paired u (source I (!side)) ys ∧ u.Disjoint x ∧ dir ∉ u ∪ x ∧
    g = (u ∪ x).insert dir (sideHeader side i xs ys)

variable {d : Directory} {dir phi : ℕ} {I : Inputs} {loc : LocatorTable} {owned : Rows 10}
  {side : Bool} {p : Point} {L : List Point}

private theorem rows_insert_union_right {h g : Rows 10} {i : ℕ} {r : Row}
    (n : i ∉ h) : (h ∪ g).insert i r = h ∪ g.insert i r := by
  apply Finmap.ext_lookup
  intro j
  by_cases e : j = i
  · subst j; rw [Finmap.lookup_insert,Finmap.lookup_union_right n,Finmap.lookup_insert]
  rw [Finmap.lookup_insert_of_ne _ e]
  by_cases m : j ∈ h
  · rw [Finmap.lookup_union_left m,Finmap.lookup_union_left m]
  rw [Finmap.lookup_union_right m,Finmap.lookup_union_right m,Finmap.lookup_insert_of_ne _ e]

theorem focus (rep : PhysRep d dir I loc phi owned) (side : Bool) :
    ∃ h g xs, owned = h ∪ g ∧ h.Disjoint g ∧ Bypass.Paired h (source I side) xs ∧
      Rest d dir I loc phi side xs g := by
  obtain ⟨i,x,l,r,xs,ys,idx,lc,rc,dr,dl,n,rfl⟩ := rep.parts
  simp only [Finmap.mem_union,not_or] at n
  obtain ⟨rl,rx⟩ := rows_disjoint_union_right.mp dr
  have separate {a b : Rows 10} {v : Row} (ab : a.Disjoint b) (free : dir ∉ a) :
      a.Disjoint (b.insert dir v) :=
    fun _ m k => (Finmap.mem_insert.mp k).elim (fun e => free (e ▸ m)) (ab _ m)
  cases side
  · refine ⟨l,_,xs,?_,separate (rows_disjoint_union_right.mpr ⟨rows_disjoint_comm rl,dl⟩)
      n.2.1,lc,⟨i,x,r,ys,idx,rc,rx,?_,rfl⟩⟩
    · rw [← rows_union_assoc,rows_union_comm rl,rows_union_assoc,rows_insert_union_right n.2.1]
      rfl
    simp only [Finmap.mem_union,not_or];exact ⟨n.1,n.2.2⟩
  refine ⟨r,_,ys,rows_insert_union_right n.1,separate (rows_disjoint_union_right.mpr ⟨rl,rx⟩)
    n.1,rc,⟨i,x,l,xs,idx,lc,dl,?_,rfl⟩⟩
  simp only [Finmap.mem_union,not_or];exact n.2

theorem split_address {xs : List ℕ} {n : ℕ} (lt : n < xs.length) :
    ∃ ls v rs, xs = ls ++ v :: rs ∧ ls.length = n := by
  induction xs generalizing n with
  | nil => simp at lt
  | cons a xs ih =>
    cases n with
    | zero => exact ⟨[],a,xs,rfl,rfl⟩
    | succ n =>
      obtain ⟨ls,v,rs,rfl,len⟩ := ih (Nat.lt_of_succ_lt_succ lt)
      exact ⟨a::ls,v,rs,rfl,by simp [len]⟩

theorem Rest.same {xs ys : List ℕ} {g : Rows 10} (rest : Rest d dir I loc phi side xs g)
    (eq : Search.front ys = Search.front xs) : Rest d dir I loc phi side ys g := by
  obtain ⟨i,x,u,zs,idx,c,sep,away,rfl⟩ := rest.parts
  exact ⟨i,x,u,zs,idx,c,sep,away,by simp [sideHeader,header,eq]⟩

theorem extendPacket {h f : Rows 10} {w : Word} {ads : List ℕ}
    (dis : h.Disjoint f) (pkt : Packet10 d f w L ads) : Packet10 d (h ∪ f) w L ads := by
  induction L generalizing w ads with
  | nil => cases ads <;> exact pkt
  | cons p ps ih =>
    cases ads with
    | nil => exact pkt
    | cons i ads =>
      obtain ⟨eq,r,lk,b,tail⟩ := pkt
      exact ⟨eq,r,under dis lk,b,ih tail⟩

end Link

end DCH.Unified.Merger.PhysMergerImpl
