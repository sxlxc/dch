module
public import DCH.Unified.Merger.DisjointCoreCreate.MarkDomain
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

open Relabel (loc data cut)
namespace Mark
variable {x : Data} {ws : Writes} {v : Loc} {c : Cut} {b : Bool} {h : Heap}
  {t : Params} {I J : Inputs}

theorem Trace.between (tr : Trace false (x.lane b) (x.cuts b) ws)
    (pr : Bridge.Projection x I J t) (mv : v ∈ x.lane b) (nc : c ∈ x.cuts b) :
    (v,c) ∈ ws ↔ Cuts.Between v c := by
  let key (v : Loc) := (v.eval t).1
  have ord : (x.lane b).Pairwise (fun i j => key i < key j) := by
    have q := upperChain_increasing (J.side b).toFinset
    rw [← pr.chain b,List.pairwise_map] at q
    exact q
  have con : ∀ {y z : Loc}, y.point = z.point → key y = key z := by
    intro y z eq;simp only [key,Loc.eval,eq]
  rw [tr.correct con ord (inactive _ _ _) v mv c nc]
  obtain ⟨u,left,el⟩ := List.mem_map.mp (tr.both nc).1
  obtain ⟨w,right,er⟩ := List.mem_map.mp (tr.both nc).2
  have p := pr.le (inAll mv) (inAll left)
  have q := pr.le (inAll right) (inAll mv)
  simp only [Loc.eval,el,er] at p q
  simp only [Cuts.Between,← Bool.not_eq_true,key,Loc.eval,p,q,not_le]

theorem Plan.marked (a : Plan x ws) (p : Assembled x h) (pr : Bridge.Projection x I J t)
    (b : Bool) : Cuts.Marked (data (links ws) x) b := by
  intro u m d n
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
  obtain ⟨c,nc,rfl⟩ := List.mem_map.mp n
  obtain ⟨l,tr,e⟩ := a.entry p mv
  refine ⟨?_,?_⟩
  · change table v.addr ws = some c.addr ↔ Cuts.Between v c
    rw [a.hit p mv nc,e,tr.between pr mv nc]
  rw [Relabel.point]
  exact tr.both (c:=c) nc

theorem Plan.shortcut (a : Plan x ws) (p : Assembled x h) :
    ∀ v ∈ (data (links ws) x).all, ∀ i ∈ v.shortcut,
      i ∈ ((data (links ws) x).cuts v.side).map Cut.addr := by
  rw [Relabel.all]
  intro u m i hi
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
  have nd := (Relabel.apart p).1
  obtain ⟨w,c,n,e,rfl⟩ := (lookup (a.sub.nodup nd)).mp hi
  obtain ⟨q,k⟩ := a.mem p n
  obtain rfl := List.inj_on_of_nodup_map nd mv q e
  rw [Relabel.cuts];exact List.mem_map_of_mem k

theorem rewrite_row {i : ℕ} {l r u w : Word}
    (nd : (keys ws).Nodup) (clean : v.shortcut = none)
    (lk : h.lookup i = some (locRow v l r u w)) (addr : i = v.addr) :
    (applyWrites h ws).lookup i = some (locRow (loc (links ws) v) l r u w) := by
  subst i
  induction ws generalizing h with
  | nil =>
    have same : loc (links []) v = v := by simp [loc,links,table,← clean]
    rw [same];exact lk
  | cons z ws ih =>
    obtain ⟨p,c⟩ := z
    obtain ⟨fr,n⟩ := List.nodup_cons.mp nd
    rw [applyWrites]
    by_cases e : v.addr = p.addr
    · rw [away (by rw [e];exact fr),stamp,← e,updField_lookup_self _ _ lk]
      congr 1
      funext j
      fin_cases j <;> first | rfl | simp [loc,links,table,locRow,e,optPtr]
    have eq : loc (links ((p,c)::ws)) v = loc (links ws) v := by simp [loc,links,table,e]
    rw [eq];exact ih n ((updField_lookup_ne _ _ (by simpa using Ne.symm e)).trans lk)

theorem Plan.edited (a : Plan x ws) (p : Assembled x h) (clean : ∀ v ∈ x.all, v.shortcut = none) :
    Relabel.Edited x (links ws) h (applyWrites h ws) :=
  ⟨fun v m _ _ _ _ lk => rewrite_row (a.sub.nodup (Relabel.apart p).1) (clean v m) lk rfl,
    fun _ n => away fun k => n (a.sub.subset k)⟩

end Mark
end DCH.Unified.Merger.DisjointCoreCreate
