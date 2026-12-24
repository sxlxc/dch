module
public import DCH.Unified.Merger.DisjointCoreWindow.OpeningStep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.Opening
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open FingerTree24Mut (Step)
open PacketSite
open Cursor (At keys)
open SplitterFast (fastSplitter K_step)
open FingerTree24SplitJoin (Rep)

variable {s t : Mem} {x : Data} {z y : SiteData} {w : Word} {h g k : Heap}
  {zs ys : List SiteData} {a b : Finset ℕ} {d : Bool} {m n : ℕ} {e : Cursor.Ends}

def first (zs : List SiteData) := front (zs.map SiteData.addr)

structure Queue (h : Heap) (d : Bool) (zs : List SiteData) : Prop where
  rows : WindowQueue.Rows h zs
  unique : (zs.flatMap SiteData.ids).Nodup
  sites : ∀ z ∈ zs, z.polarity = d ∧ z.closed = true ∧ (z.leftUsed = false ∧ z.rightUsed = false) ∧
    CertRefine.Seed.Contains z.storage h ∧
    ∃ c, fastSplitter.closed z.handle z.entries c z.splitterPhi z.storage

inductive Batch (h : Heap) (table : ℕ → Cursor.Ends) :
    ℕ → List SiteData → List SiteData → ℕ → Finset ℕ → Prop
  | nil (n : ℕ) : Batch h table n [] [] 0 ∅
  | cons {n : ℕ} {z y : SiteData} {zs ys : List SiteData} {m k : ℕ} {a b : Finset ℕ} (change : Change z y m a)
      (row : Placed h y (first ys) (table n)) (more : Batch h table n zs ys k b) :
      Batch h table (n+1) (z::zs) (y::ys) (m+k) (a ∪ b)

theorem Effect.join (one : Effect h g [z] a) (more : Effect g k zs b) :
    Effect h k (z::zs) (a ∪ b) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [more.domain,one.domain];ext;simp;tauto
  · intro i m
    rw [List.flatMap_cons,List.mem_append,not_or] at m
    exact (more.keep _ m.2).trans (one.keep _ (by simpa using m.1))
  swap
  · intro i off hit
    rw [List.flatMap_cons,List.mem_append,not_or] at off
    rw [Finset.mem_union,not_or] at hit
    exact (more.fixed _ off.2 hit.2).trans (one.fixed _ (by simpa using off.1) hit.1)
  intro i hit
  rcases Finset.mem_union.mp hit with left|right
  · obtain ⟨mem,site⟩ := one.owned _ left
    exact ⟨mem,List.mem_append_left _ (by simpa using site)⟩
  obtain ⟨mem,site⟩ := more.owned _ right
  rw [←Finmap.mem_keys,one.domain,Finset.mem_sdiff] at mem
  exact ⟨Finmap.mem_keys.mp mem.1,List.mem_append_right _ site⟩

theorem Placed.move (row : Placed h y w e)
    (keep : ∀ i ∈ y.ids, g.lookup i = h.lookup i) : Placed g y w e := by
  obtain ⟨⟨p,q,rd,tree⟩,st⟩ := row
  exact ⟨⟨p,q,rd.move fun i m => keep i (key_id m),tree⟩,fun i r lk =>
    (keep i (storage_id (Finmap.mem_of_lookup_eq_some lk))).trans (st i r lk)⟩

theorem Queue.ready (q : Queue h d (z::zs)) : Ready h z (first zs) := by
  obtain ⟨⟨p,r,rd⟩,_⟩ := q.rows
  obtain ⟨_,cl,unused,stored,tree⟩ := q.sites _ List.mem_cons_self
  exact ⟨⟨p,r,rd.1,rd.2.1,rd.2.2⟩,(List.nodup_append.mp q.unique).1,stored,tree,cl,unused⟩

theorem Queue.advance (q : Queue h d (z::zs)) (one : Effect h g [z] a) :
    Queue g d zs := by
  obtain ⟨_,nd,sep⟩ := List.nodup_append.mp q.unique
  have keep (i) (m : i ∈ zs.flatMap SiteData.ids) : g.lookup i = h.lookup i :=
    one.keep _ fun hit => sep _ (by simpa using hit) i m rfl
  refine ⟨Cursor.moveRows q.rows.2 (fun i m => keep i ((Cursor.subkeys _).subset m)),nd,?_⟩
  intro u mu
  obtain ⟨p,c,flags,store,tree⟩ := q.sites u (.tail _ mu)
  refine ⟨p,c,flags,?_,tree⟩
  intro i r lk
  exact (keep _ (List.mem_flatMap.mpr ⟨u,mu,storage_id (Finmap.mem_of_lookup_eq_some lk)⟩)).trans
    (store _ _ lk)

variable {table : ℕ → Cursor.Ends}

theorem Batch.addresses (batch : Batch h table n zs ys m a) :
    ys.map SiteData.addr = zs.map SiteData.addr := by
  induction batch with
  | nil => rfl
  | cons ch _ _ ih => rw [List.map_cons,List.map_cons,ch.addr,ih]

theorem Batch.worklist (batch : Batch h table n zs ys m a) :
    DisjointCoreTwoPhase.Worklist h ys := by
  induction batch with
  | nil => trivial
  | cons _ row _ ih =>
    obtain ⟨_,_,at_,_⟩ := row.rows
    exact ⟨⟨_,_,_,_,_,_,at_.site,at_.lo,at_.hi⟩,ih⟩

theorem Batch.reserve (batch : Batch h table n zs ys m a) :
    archiveReserve ys = archiveReserve zs + surcharge m := by
  induction batch with
  | nil => simp [surcharge]
  | cons ch _ _ ih =>
    have fee := ch.fee
    simp only [archiveReserve,List.map_cons,List.sum_cons,surcharge,Nat.mul_add] at ih fee ⊢
    omega

end DCH.Unified.Merger.DisjointCoreWindow.Opening
