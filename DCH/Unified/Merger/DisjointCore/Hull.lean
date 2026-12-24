module
public import DCH.Unified.Merger.DisjointCore.Structural
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (values bit)
variable {x : Data} {root : ℕ} {h : Heap}

theorem Graph.hullRow (g : Graph x root h) {v : Loc} (m : v ∈ x.hull) :
    let ids := x.hull.map Loc.addr
    ∃ r, h.lookup v.addr = some r ∧ r 0 = optPtr v.base ∧ r 9 = next ids (ids.idxOf v.addr) := by
  have lane : ∃ b, v ∈ x.lane b := by
    rcases List.mem_append.mp (g.hull m) with a|a
    · exact ⟨false,a⟩
    exact ⟨true,a⟩
  obtain ⟨b,l⟩ := lane
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp l
  obtain ⟨_,_,_,p,q,links,look⟩ := (g.lanes b).cells i hi
  rw [Data.hullLinks,ite_eq_left (List.mem_map_of_mem m)] at links
  exact ⟨_,look,rfl,links.2⟩

private theorem pathOfNext (ids : List ℕ)
    (links : ∀ i (hi : i < ids.length), ∃ r, h.lookup ids[i] = some r ∧
      r 9 = next ids i) : Spine 9 h (front ids) ids := by
  induction ids with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨r,lk,eq⟩ := links 0 (by simp)
    refine ⟨rfl,r,lk,?_⟩
    rw [eq]
    have step : next (a::as) 0 = front as := by cases as <;> rfl
    rw [step]
    exact ih fun i hi => links (i+1) (by simpa using hi)

theorem Graph.hullSpine (g : Graph x root h) :
    Spine 9 h (front (x.hull.map Loc.addr)) (x.hull.map Loc.addr) := by
  apply pathOfNext
  intro i hi
  obtain ⟨v,m,e⟩ := List.mem_map.mp (List.getElem_mem hi)
  obtain ⟨r,lk,_,eq⟩ := g.hullRow m
  rw [e,g.simple.idxOf_getElem i hi] at eq
  exact ⟨r,e ▸ lk,eq⟩

namespace Report

def Path (v : TieBookWrapper.Data) (h : Heap) : Word → List Point → Prop
  | w, [] => ∃ a r, w = .ptr a ∧ h.lookup a = some r ∧ r 0 = .nil
  | w, p::ps => ∃ r, w = .ptr (v p).inner ∧ h.lookup (v p).inner = some r ∧
    r 0 = .ptr (v p).base ∧ r 4 = bit (v p).side ∧ Path v h (r 9) ps

theorem fromSpine {v : TieBookWrapper.Data} {w : Word} {d e f : ℕ} {ps : List Point}
    (sp : Spine 9 h w (ps.map (fun p => (v p).inner) ++ [d,e,f]))
    (stop : ∃ r, h.lookup d = some r ∧ r 0 = .nil)
    (cells : ∀ p ∈ ps, ∃ r, h.lookup (v p).inner = some r ∧
      r 0 = .ptr (v p).base ∧ r 4 = bit (v p).side) : Path v h w ps := by
  induction ps generalizing w with
  | nil =>
    obtain ⟨r,l,z⟩ := stop
    exact ⟨_,_,sp.1,l,z⟩
  | cons p ps ih =>
    obtain ⟨r,l,b,y⟩ := cells p List.mem_cons_self
    obtain ⟨cur,q,k,tail⟩ := sp
    obtain rfl := Option.some.inj (l.symm.trans k)
    exact ⟨_,cur,l,b,y,ih tail (fun _ m => cells _ (.tail _ m))⟩

theorem start {d : Directory} {I : Inputs} {H : Finset Point} {u k}
    (rep : DraftRep d root I H u k h) :
    ∃ r a b c x y z, h.lookup root = some r ∧ r 8 = .ptr a ∧ h.lookup a = some x ∧
      x 9 = .ptr b ∧ h.lookup b = some y ∧ y 9 = .ptr c ∧ h.lookup c = some z ∧
      Path (values d I H u) h (z 9) I.visible := by
  obtain ⟨X,g,l,_⟩ := rep.layout
  obtain ⟨a,b,c,j,e,f,nil,m,order⟩ := l.publicOrder
  obtain ⟨r,lk,base,_⟩ := g.hullRow m
  rw [nil] at base
  have path := g.hullSpine
  rw [order] at path
  obtain ⟨_,ra,la,ab,rb,lb,bc,rc,lc,tail⟩ := path
  refine ⟨_,a.addr,b.addr,c.addr,_,_,_,g.header,?_,la,ab,lb,bc,lc,
    fromSpine (d:=j.addr) (e:=e.addr) (f:=f.addr) tail ⟨_,lk,base⟩ rep.locator_base⟩
  change front (X.hull.map Loc.addr) = _
  rw [order]
  rfl

end Report

end DCH.Unified.Merger.DisjointCore
