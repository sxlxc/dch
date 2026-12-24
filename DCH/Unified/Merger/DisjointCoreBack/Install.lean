module
public import DCH.Unified.Merger.DisjointCoreBack.JobTable
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open DisjointCoreFront

def boxHead (zs : List Job) := front (zs.map Job.box)
def sites (zs : List Job) := zs.map fun z => z.site.addr
def installBypassesCoreRoutine := repeatWhileNeq 16 17 8 installOneIndexed
/-- The stable owner index retains all four endpoint pointers. Bypasses belong to
a single repair pass, so publishing jobs leaves the outside links unchanged. -/
def installed (js : Bypasses) (_zs : List Job) := js

def Pending (x : Data) (h : Heap) : List Job → Prop
  | [] => True
  | z::zs => z.Ready x h (boxHead zs) ∧ Pending x h zs

structure Inserted (tab : IncidentTable) (x : Data) (h g : Heap) (zs : List Job) (is_ : List ℕ) : Prop where
  fresh : ∀ i ∈ is_, i ∉ h
  unique : is_.Nodup
  keys : g.keys = is_.toFinset ∪ h.keys
  rows : List.Forall₂ (fun z i => z.Written g i) zs is_
  same : ∀ i, Away x i → i ∈ h → i ∉ sites zs → OutsideTable x tab i → g.lookup i = h.lookup i
  table : ∀ v ∈ x.all, RoutedLoc g v (assigned tab zs is_ v)

variable {s : OwnerStore} {x : Data} {j : Bypasses} {zs : List Job} {h g : Heap}

theorem Pending.move (a : Pending x h zs)
    (eq : ∀ i, Away x i → i ∈ h → i ∈ (zs.map Job.box ++ sites zs) → g.lookup i = h.lookup i) :
    Pending x g zs := by
  induction zs with
  | nil => trivial
  | cons z zs ih =>
    obtain ⟨p,tail⟩ := a
    obtain ⟨r,rd,t⟩ := p.inbox
    refine ⟨⟨⟨_,(eq _ p.external (Finmap.mem_of_lookup_eq_some rd)
      (by simp)).trans rd,t⟩,(eq _ p.apart (Finmap.mem_of_lookup_eq_some p.header)
      (by simp [sites])).trans p.header,p.vacant,p.apart,p.external,p.ports⟩,ih tail ?_⟩
    intro i m n k
    apply eq i m n
    simp [sites] at k ⊢
    exact k.elim (fun y => .inr (.inl y)) (fun y => .inr (.inr (.inr y)))

theorem Tracks.away {i : ℕ} (a : Tracks x j h) (fr : i ∉ h) : Away x i := by
  intro b m
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp m
  have e : addr x b k = (nodes x b)[k] := by simp [addr,MergerReplace.Search.atAddr,hk]
  rw [← e] at fr
  exact fr (Finmap.mem_of_lookup_eq_some ((a.lane b).nodeRow k
    (show k < (path x b).length by rwa [path_length])))

theorem installBypassesCoreRoutine_runs (a : Pending x s.heap zs) (t : Tracks x j s.heap)
    {tab : IncidentTable} (tb : JobTable x s.heap tab zs)
    (nd : (sites zs).Nodup) (off : List.Disjoint (zs.map Job.box) (sites zs))
    (cur : s.reg 16 = boxHead zs) (nil : s.reg 17 = .nil) :
    ∃ u ids, installBypassesCoreRoutine.Runs s u (69*zs.length+1) (s.size+zs.length) ∧
      Tracks x (installed j zs) u.heap ∧ Inserted tab x s.heap u.heap zs ids := by
  induction zs generalizing j s tab with
  | nil =>
    exact ⟨s,[],whileNeq_done (cur.trans nil.symm),t,by simp,by simp,by simp,.nil,(fun _ _ _ _ _ => rfl),tb.rows⟩
  | cons z zs ih =>
    obtain ⟨ok,tail⟩ := a
    obtain ⟨u,i,g,run,n,k,fr,keys,row,t',eq,frame⟩ := installOneIndexed_runs ok t cur
      (tb.dest ok.apart (by simp [Job.ends])) (tb.dest ok.apart (by simp [Job.ends]))
      (tb.dest ok.apart (by simp [Job.ends])) (tb.dest ok.apart (by simp [Job.ends]))
    have new : JobTable x u.heap (tab.assign (z.owner i)) zs := by
      rw [eq];exact tb.advance frame
    have keep (l) (m : Away x l) (old : l ∈ s.heap) (no : l ≠ z.site.addr)
        (free : OutsideTable x tab l) : u.heap.lookup l = s.heap.lookup l := by
      rw [eq];exact (tb.away free).trans (frame _ m old no)
    have clean (l) (hit : l ∈ zs.map Job.box ++ sites zs) : OutsideTable x tab l := by
      rcases List.mem_append.mp hit with a|a
      · obtain ⟨q,m,rfl⟩ := List.mem_map.mp a
        exact (tb.jobs q (.tail _ m)).2.1
      obtain ⟨q,m,rfl⟩ := List.mem_map.mp a
      exact (tb.jobs q (.tail _ m)).2.2.1
    obtain ⟨ne,rest⟩ := List.nodup_cons.mp nd
    have more : Pending x u.heap zs := by
      apply tail.move
      intro l m live hit
      refine keep _ m live ?_ (clean _ hit)
      rintro rfl
      exact (List.mem_append.mp hit).elim (fun e => off (.tail _ e) List.mem_cons_self) ne
    obtain ⟨v,ids,go,tracks,out⟩ := ih more t' new rest
      (by intro l m y;exact off (.tail _ m) (.tail _ y)) n (k.trans nil)
    have inc (l) (m : l ∈ s.heap) : l ∈ u.heap :=
      Finmap.mem_keys.mp (keys.symm ▸ Finset.mem_insert_of_mem (Finmap.mem_keys.mpr m))
    have live := Finmap.mem_of_lookup_eq_some row.1
    have ni : i ∉ sites zs := by
      intro m
      obtain ⟨q,mq,e⟩ := List.mem_map.mp m
      have mem : ∀ z ∈ zs, z.site.addr ∈ s.heap := by
        clear * - tail
        induction zs with
        | nil => simp
        | cons b bs ih' =>
          intro z mz
          rcases List.mem_cons.mp mz with rfl|r
          · exact Finmap.mem_of_lookup_eq_some tail.1.header
          exact ih' tail.2 z r
      exact fr (e ▸ mem q mq)
    have sz := run.output_size
    have diff : s.reg 16 ≠ s.reg 17 := by rw [cur,nil];simp [boxHead,front,optPtr]
    refine ⟨_,i::ids,(whileNeq_step diff run go).mono (by simp;omega) (by simp;omega),tracks,
      ?_,List.nodup_cons.mpr ⟨fun m => out.fresh _ m live,out.unique⟩,?_,.cons ?_ out.rows,?_,out.table⟩
    · intro l m
      rcases List.mem_cons.mp m with rfl|m
      · exact fr
      exact fun h => out.fresh _ m (inc _ h)
    · rw [out.keys,keys,List.toFinset_cons];ext;simp
    · have free : OutsideTable x tab i := fun v m e =>
        fr (e ▸ Finmap.mem_of_lookup_eq_some (tb.rows v m).record)
      exact ⟨(out.same _ (t.away fr) live ni free).trans row.1,
        (out.same _ ok.apart (Finmap.mem_of_lookup_eq_some row.2) ne
          (tb.jobs z List.mem_cons_self).2.2.1).trans row.2⟩
    intro l m h no free
    obtain ⟨y,w⟩ := not_or.mp (mt List.mem_cons.mpr no)
    exact (out.same _ m (inc _ h) w free).trans (keep _ m h y free)

theorem installed_owned (base : Owned x j)
    (_arcs : ∀ z ∈ zs, Witness x false z.west ∧ Witness x true z.east) :
    Owned x (installed j zs) := base

end DCH.Unified.Merger.DisjointCoreBack
