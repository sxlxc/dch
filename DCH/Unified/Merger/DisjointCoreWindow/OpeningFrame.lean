module
public import DCH.Unified.Merger.DisjointCoreWindow.BandReopen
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

variable {s t : ArchivePath.State} {z y : SiteData} {h g : Heap} {p q w : Word}

def Above (s t : ArchivePath.State) := ∀ i : Fin 124, 37 ≤ i.val → t.reg i = s.reg i

private def low : Step 124 10 → Prop
  | .clear d | .const _ d | .copy _ d | .read _ _ d | .alloc d => d.val < 37
  | .seq a b | .ifEq _ _ a b | .ifLt _ _ a b => low a ∧ low b
  | _ => True

private theorem low_keeps {a : Step 124 10} (ok : low a) (ev : a.exec s = some t) :
    Above s t := by
  intro i hi
  induction a generalizing s t with
  | skip => cases ev; rfl
  | clear d | const _ d | copy _ d | alloc d =>
    change d.val < 37 at ok
    cases ev
    exact Function.update_of_ne (show i ≠ d by omega) ..
  | read b _ d =>
    change d.val < 37 at ok
    cases e : s.reg b <;> simp [Step.exec,e] at ev
    obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp ev
    cases last
    exact Function.update_of_ne (show i ≠ d by omega) ..
  | write b _ _ =>
    cases e : s.reg b <;> simp [Step.exec,e] at ev
    obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp ev
    cases last
    rfl
  | free b =>
    cases e : s.reg b <;> simp [Step.exec,e] at ev
    obtain ⟨_,rfl⟩ := ev; rfl
  | seq _ _ l r =>
    obtain ⟨u,x,y⟩ := Option.bind_eq_some_iff.mp ev
    exact (r ok.2 y).trans (l ok.1 x)
  | ifEq _ _ _ _ l r =>
    rw [Step.exec] at ev
    split at ev
    · exact l ok.1 ev
    exact r ok.2 ev
  | ifLt b c _ _ l r =>
    cases e : s.reg b <;> cases f : s.reg c <;> simp [Step.exec,e,f] at ev
    split at ev
    · exact l ok.1 ev
    exact r ok.2 ev

theorem finish_above {d : Bool} (ev : (directFinish d).exec s = some t) : Above s t :=
  low_keeps (by simp [directFinish,directInstall,Cursor.publish,Step.seqList,low]) ev

def surcharge (m : ℕ) := rate_sp * (K_step * m)

def removed (z : SiteData) : Finset ℕ :=
  match z.handle with
  | .ptr i => {i}
  | _ => ∅

def slots (s : ArchivePath.State) : Cursor.Ends := ⟨s.reg 33,s.reg 34,s.reg 35,s.reg 36⟩

structure Ready (h : Heap) (z : SiteData) (w : Word) : Prop where
  rows : ∃ p q, At h z p q w .nil .nil .nil .nil
  distinct : z.ids.Nodup
  stored : CertRefine.Seed.Contains z.storage h
  tree : ∃ c, fastSplitter.closed z.handle z.entries c z.splitterPhi z.storage
  closed : z.closed = true
  unused : z.leftUsed = false ∧ z.rightUsed = false

theorem Ready.off (rd : Ready h z w) (i) (m : i ∈ keys z) : i ∉ z.storage.keys :=
  fun hit => (List.nodup_append.mp rd.distinct).2.2 _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ m)))
    _ (Finset.mem_toList.mpr hit) rfl

theorem Ready.unique (rd : Ready h z w) : (keys z).Nodup :=
  (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp
    (List.nodup_append.mp rd.distinct).1).1).1).1

/-- A nonempty splitter remains in its physical layout until a cut or a query. -/
def Retained (z : SiteData) := ∃ j, Suspended z j

def Represents (y : SiteData) (p q : Word) :=
  if y.closed then Retained y else
    ∃ n, Rep y.handle p q y.entries n y.storage ∧ y.splitterPhi = fastSplitter.openPhi y.entries n

structure Placed (h : Heap) (y : SiteData) (w : Word) (e : Cursor.Ends) : Prop where
  rows : ∃ p q, At h y p q w e.head e.tail e.west e.east ∧ Represents y p q
  stored : CertRefine.Seed.Contains y.storage h

structure Change (z y : SiteData) (m : ℕ) (gone : Finset ℕ) : Prop where
  addr : y.addr = z.addr
  bounds : y.lo = z.lo ∧ y.hi = z.hi
  payload : y.inner = z.inner ∧ y.keys = z.keys
  owner : y.owner = z.owner
  flags : Handoff.flags y = Handoff.flags z
  mode : y.closed = true → Retained z
  retained : y.closed = true → y = z
  storage : y.storage.keys = z.storage.keys \ gone
  ids : ∀ i, i ∈ y.ids ↔ i ∈ z.ids ∧ i ∉ gone
  freed : ∀ i ∈ gone, z.handle = .ptr i ∧ i ∈ z.storage
  fee : siteReserve y = siteReserve z + surcharge m
  bound : m ≤ 4

structure Effect (h g : Heap) (zs : List SiteData) (gone : Finset ℕ) : Prop where
  domain : g.keys = h.keys \ gone
  keep : ∀ i ∉ zs.flatMap SiteData.ids, g.lookup i = h.lookup i
  owned : ∀ i ∈ gone, i ∈ h ∧ i ∈ zs.flatMap SiteData.ids
  fixed : ∀ i ∉ zs.flatMap keys, i ∉ gone → g.lookup i = h.lookup i

structure Done (s t : ArchivePath.State) (z y : SiteData) (w : Word) (m : ℕ)
    (gone : Finset ℕ) : Prop where
  above : Above s t
  next : t.reg 4 = w
  change : Change z y m gone
  placed : Placed t.heap y w (slots s)
  effect : Effect s.heap t.heap [z] gone

end DCH.Unified.Merger.DisjointCoreWindow.Opening
