module
public import DCH.Unified.Merger.DisjointCoreCreate.CutRetire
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
open SymbolicCreate (HeapSub)
namespace Cuts

variable {x : Data} {g h k : Heap} {l r : List Cut} {w z : Word}

theorem Tape.own (a : Tape g w l) : shortcuts.owns (front (l.map Cut.addr)) g :=
  head_of a.links ▸ (show shortcuts.owns w g from a.owned 31)

theorem body_keys (a : Bare x) :
    (withCuts x l r).bodyIds = x.bodyIds ++ (l.flatMap Cut.ids ++ r.flatMap Cut.ids) := by
  rw [a.ids_eq]
  simp [withCuts,Data.bodyIds,Data.ids,Data.both,a.sites,ids,Data.all]

theorem newInventory (a : Bare x) (p : Assembled x h) (lg : Tape g w l) (rk : Tape k z r)
    (sep : g.Disjoint (k ∪ h)) (dis : k.Disjoint h) :
    Inventory (g ∪ (k ∪ h)) (withCuts x l r).bodyIds := by
  have orig : Inventory h x.bodyIds := ⟨p.cover,by rw [p.cover,List.toFinset_card_of_nodup p.unique]⟩
  have q := lg.inv.join (rk.inv.join orig dis) sep
  rw [body_keys a]
  refine ⟨?_,?_⟩
  · rw [q.keys];simp only [List.toFinset_append];ac_rfl
  rw [q.count];simp only [List.length_append];omega

private theorem vacantSites (f : Heap) : sites.owns .nil f ↔ f = ∅ := by
  constructor
  · intro q;cases q;rfl
  rintro rfl;exact Chain.nil

private theorem vacantCuts (f : Heap) (q : shortcuts.owns .nil f) : f = ∅ := by
  cases q;rfl

private theorem add (a b c d : Destructor 33) (t u : Row) (kids : Fields 33)
    (spec : kids = (Fields.child 4 a (.child 5 a (.child 6 b (.child 7 b
    (.child 2 c (.child 3 c (.child 0 d (.child 1 d .empty)))))))))
    (a0 : ∀ f, a.owns .nil f ↔ f = ∅) (b0 : ∀ f, b.owns .nil f → f = ∅)
    (p : kids.owns t h)
    (v4 : t 4 = .nil) (v5 : t 5 = .nil) (v6 : t 6 = .nil) (v7 : t 7 = .nil)
    (same : ∀ i : Fin 10, i.val < 6 → u i = t i)
    (lg : b.owns (u 6) g) (rk : b.owns (u 7) k)
    (sep : g.Disjoint (k ∪ h)) (dis : k.Disjoint h) :
    kids.owns u (g ∪ (k ∪ h)) := by
  rw [spec] at p ⊢
  obtain ⟨_,_,e,_,ob,_,_,q,_,od,_,_,y,_,oi,_,n,z,_,om,rest⟩ := p
  rw [v4,a0] at ob
  rw [v5,a0] at od
  rw [v6] at oi
  rw [v7] at om
  have eq : h = n := by rw [e,q,y,z,ob,od,b0 _ oi,b0 _ om];simp
  subst n
  obtain ⟨g₁,g₂,ht,sd,t₁,g₃,g₄,ht',sd',t₂,b₁,b₂,he,sb,p₁,c₁,c₂,hh,sc,p₂,fin⟩ := rest
  refine ⟨∅,_,Finmap.empty_union.symm,emptySep _,?_,
    ∅,_,Finmap.empty_union.symm,emptySep _,?_,g,_,rfl,sep,lg,k,h,rfl,dis,rk,
    g₁,g₂,ht,sd,?_,g₃,g₄,ht',sd',?_,b₁,b₂,he,sb,?_,c₁,c₂,hh,sc,?_,fin⟩
  · rw [same 4 (by decide),v4,a0]
  · rw [same 5 (by decide),v5,a0]
  · rw [same 2 (by decide)];exact t₁
  · rw [same 3 (by decide)];exact t₂
  · rw [same 0 (by decide)];exact p₁
  rw [same 1 (by decide)];exact p₂

private theorem add_cuts (t u : Row) (p : children.owns t h)
    (v4 : t 4 = .nil) (v5 : t 5 = .nil) (v6 : t 6 = .nil) (v7 : t 7 = .nil)
    (same : ∀ i : Fin 10, i.val < 6 → u i = t i)
    (lg : shortcuts.owns (u 6) g) (rk : shortcuts.owns (u 7) k)
    (sep : g.Disjoint (k ∪ h)) (dis : k.Disjoint h) :
    children.owns u (g ∪ (k ∪ h)) :=
  add sites shortcuts search.lift.lift locators t u children rfl
    vacantSites vacantCuts p v4 v5 v6 v7 same lg rk sep dis

private theorem firstSix (x : Data) (l r : List Cut) (i : Fin 10) (hi : i.val < 6) :
    headerRow (withCuts x l r) i = headerRow x i := by
  fin_cases i <;> first | contradiction | simp [DisjointCore.headerRow,withCuts]

theorem child_owns (a : Bare x) (p : Assembled x h) (lg : Tape g w l) (rk : Tape k z r)
    (sep : g.Disjoint (k ∪ h)) (dis : k.Disjoint h) :
    children.owns (headerRow (withCuts x l r)) (g ∪ (k ∪ h)) := by
  refine add_cuts _ _ p.partition ?_ ?_ ?_ ?_ (firstSix x l r) ?_ ?_ sep dis
  · change front ((x.archive false).map SiteData.addr) = _;rw [a.sites];rfl
  · change front ((x.archive true).map SiteData.addr) = _;rw [a.sites];rfl
  · change front ((x.cuts false).map Cut.addr) = _;rw [a.cuts];rfl
  · change front ((x.cuts true).map Cut.addr) = _;rw [a.cuts];rfl
  · change shortcuts.owns (front (l.map Cut.addr)) g;exact lg.own
  change shortcuts.owns (front (r.map Cut.addr)) k;exact rk.own

end Cuts
end DCH.Unified.Merger.DisjointCoreCreate
