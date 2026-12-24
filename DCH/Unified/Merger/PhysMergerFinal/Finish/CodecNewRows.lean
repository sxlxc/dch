module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecLinked
import Mathlib.Tactic

/-! The replacement packet consists of exactly four disjoint rows per new vertex. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane


open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

variable {idx : IncidentRec} {base outer extra patch z : Heap} {tab : IncidentTable}
  {s t : Full} {e : Option Endpoints}


def blocks (vs : List Loc) (tab : IncidentTable) :=
  vs.map Loc.addr ++ vs.map Loc.cache ++ vs.map Loc.node ++ vs.map (fun v => (tab v).addr)

structure PatchTable (h : Heap) (vs : List Loc) (tab : IncidentTable) : Prop where
  nd : (blocks vs tab).Nodup
  cover : h.keys = (blocks vs tab).toFinset
  blank : ∀ v ∈ vs, tab v = IncidentRec.blank (tab v).addr
  idx : ∀ v ∈ vs, IndexedLoc h v (tab v)

variable (ready : PacketReady x a lo hi pkt h vs t)
include ready
theorem new_index : ∃ tab : IncidentTable, ∀ v ∈ vs, tab v = IncidentRec.blank (tab v).addr ∧
    IndexedLoc h v (tab v) ∧ ∀ w ∈ vs, DisjointCoreWindow.Avoids (tab v).addr (pins w) := by
  obtain ⟨_,_,each⟩ := ready.chart
  have ok (v : Loc) : ∃ k, v ∈ vs → k = IncidentRec.blank k.addr ∧
      IndexedLoc h v k ∧ ∀ w ∈ vs, DisjointCoreWindow.Avoids k.addr (pins w) := by
    by_cases mv : v ∈ vs
    · obtain ⟨_,idx,⟨⟨_,lk,ptr,cut⟩,_⟩,avoid⟩ := ready.assets _ mv
      obtain ⟨_,i,_,_,⟨_,rd,word⟩,blank⟩ := each _ mv
      cases Option.some.inj (rd.symm.trans lk)
      have eq := Word.ptr.inj (word.symm.trans ptr)
      rw [eq] at blank
      exact ⟨.blank idx.addr,fun _ => ⟨rfl,⟨⟨_,lk,ptr,cut⟩,blank⟩,avoid⟩⟩
    exact ⟨.blank 0,fun h => (mv h).elim⟩
  exact Classical.skolem.mp ok

theorem patch_table : ∃ tab, PatchTable h vs tab := by
  obtain ⟨tab,prop⟩ := new_index ready
  have cache {v : Loc} (m : v ∈ vs) := (ready.pointers.info _ m).2.2
  have dis {v u : Loc} (m : v ∈ vs) (n : u ∈ vs) : v.cache ≠ u.addr ∧ v.cache ≠ u.node ∧
      v.cache ≠ (tab u).addr := by
    have lk := cache m
    refine ⟨?_,?_,?_⟩
    · intro eq
      rw [eq] at lk
      obtain ⟨_,rd,tag,_⟩ := ready.pointers.rows _ n
      cases Option.some.inj (rd.symm.trans lk)
      contradiction
    · intro eq
      rw [eq] at lk
      obtain ⟨_,_,span⟩ := List.append_of_mem n
      obtain ⟨_,_,_,_,rd⟩ := TaggedLane.read ready.tagged span
      have same := Option.some.inj (rd.symm.trans lk)
      exact Word.noConfusion (congrFun same 7)
    intro eq
    rw [eq] at lk
    have rd := (prop _ n).2.1.record
    have same := Option.some.inj (rd.symm.trans lk)
    rw [(prop _ n).1,incident_blank] at same
    exact Word.noConfusion (congrFun same 6)
  have ad := ready.pointers.unique
  have cd : (vs.map Loc.cache).Nodup := by
    apply ad.of_map.map_on
    intro v mv u mu eq
    change v.cache = u.cache at eq
    have lk := cache mv
    rw [eq] at lk
    have same := Option.some.inj (lk.symm.trans (cache mu))
    exact List.inj_on_of_nodup_map ad mv mu (Word.ptr.inj (congrFun same 6))
  have ix : (vs.map (fun v => (tab v).addr)).Nodup := by
    apply ad.of_map.map_on
    intro v mv u mu eq
    obtain ⟨_,lk,a,_⟩ := (prop _ mv).2.1.loc
    obtain ⟨_,rd,b,_⟩ := (prop _ mu).2.1.loc
    apply List.inj_on_of_nodup_map ad mv mu
    exact ready.chart.unique mv mu lk rd (a.trans ((congrArg Word.ptr eq).trans b.symm))
  have nd : (blocks vs tab).Nodup := by
    simp only [blocks,List.nodup_append]
    refine ⟨⟨⟨ad,cd,?_⟩,TaggedLane.Tagged.nd ready.tagged,?_⟩,ix,?_⟩
    · intro i m j n
      obtain ⟨_,m',rfl⟩ := List.mem_map.mp m
      obtain ⟨_,n',rfl⟩ := List.mem_map.mp n
      exact (dis n' m').1.symm
    · intro i m j n
      obtain ⟨_,n',rfl⟩ := List.mem_map.mp n
      rcases List.mem_append.mp m with p|p
      · obtain ⟨_,m',rfl⟩ := List.mem_map.mp p
        exact (ready.separate _ n' _ m').symm
      obtain ⟨_,m',rfl⟩ := List.mem_map.mp p
      exact (dis m' n').2.1
    intro i m j n
    obtain ⟨_,n',rfl⟩ := List.mem_map.mp n
    simp only [List.mem_append,List.mem_map] at m
    rcases m with (⟨_,m,rfl⟩|⟨_,m,rfl⟩)|⟨_,m,rfl⟩
    · exact ((prop _ n').2.2 _ m).1.symm
    · exact (dis m n').2.2
    exact ((prop _ n').2.2 _ m).2.symm
  refine ⟨tab,nd,?_,fun _ m => (prop _ m).1,fun _ m => (prop _ m).2.1⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro i m
    simp only [blocks,List.mem_toFinset,List.mem_append,List.mem_map,Finmap.mem_keys] at m ⊢
    rcases m with (((⟨_,m,rfl⟩|⟨_,m,rfl⟩)|⟨_,m,rfl⟩)|⟨_,m,rfl⟩)
    · exact ready.assets.loc m
    · exact Finmap.mem_of_lookup_eq_some (cache m)
    · exact TaggedLane.Tagged.mem ready.tagged m
    exact Finmap.mem_of_lookup_eq_some (prop _ m).2.1.record
  have len : vs.length = pkt.length := by simpa [packet] using congrArg List.length ready.points
  rw [List.toFinset_card_of_nodup nd,ready.size]
  simp only [blocks,List.length_append,List.length_map,len]
  omega

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
