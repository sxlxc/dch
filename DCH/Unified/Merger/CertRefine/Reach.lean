module

public import DCH.Unified.Merger.CertRefine.Release
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.CertRefine.Release
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

def cache (b : Rows 10) (c : Cell) : ℕ :=
  match b.lookup c.addr with
  | some r => match r 2 with
    | .ptr j => j
    | _ => 0
  | none => 0

variable {a b h : Rows 10} {xs : List Cell} {d : Directory}

private theorem links {ps tag} (chain : ChainRep d tag ps xs h)
    (inc : ∀ i r, h.lookup i = some r → a.lookup i = some r) (chg : Changed a b) :
    Thread b (cache b) xs ∧ (ids (cache b) xs).toFinset = h.keys := by
  have shell {c : Cell} {j next} (lk : h.lookup c.addr = some (locatorRow c.base j next)) :
      cache b c = j ∧ ∃ r, b.lookup c.addr = some r ∧ r 1 = next ∧ r 2 = .ptr j := by
    obtain ⟨r,rd,eq,_⟩ := chg.2 _ _ (inc _ _ lk)
    have ptr : r 2 = .ptr j := by rw [eq 2 (by decide) (by decide)]; simp [locatorRow]
    exact ⟨by simp [cache,rd,ptr],r,rd,by rw [eq 1 (by decide) (by decide)];simp [locatorRow],ptr⟩
  have get (c : Cell) (m : c ∈ xs) :
      cache b c ∈ h.keys ∧ cache b c ∈ b ∧
      ∀ r, h.lookup c.addr = some r → ∃ v, b.lookup c.addr = some v ∧
        v 1 = r 1 ∧ v 2 = .ptr (cache b c) := by
    obtain ⟨j,w,l,rd⟩ := chain.rows _ m
    obtain ⟨eq,v,lk,n,p⟩ := shell l
    rw [eq]
    refine ⟨Finmap.mem_of_lookup_eq_some rd,Finmap.mem_keys.mp (chg.1.symm ▸
      Finmap.mem_of_lookup_eq_some (inc _ _ rd)),?_⟩
    intro r hr
    obtain rfl := Option.some.inj (hr.symm.trans l)
    exact ⟨v,lk,by simp [n,locatorRow],p⟩
  constructor
  · have src := chain.links
    clear chain shell
    induction xs with
    | nil => trivial
    | cons c cs ih =>
      obtain ⟨⟨r,rd,_,n⟩,_,tail⟩ := src
      obtain ⟨_,m,p⟩ := get c List.mem_cons_self
      obtain ⟨v,l,x,y⟩ := p r rd
      exact ⟨⟨v,l,x.trans n,y⟩,m,ih (fun q mq => get q (.tail _ mq)) tail⟩
  ext i
  simp only [ids,List.mem_toFinset,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨c,m,rfl | rfl⟩
    · exact chain.mem m
    exact (get c m).1
  intro m
  obtain ⟨c,mc,rfl | ⟨w,l⟩⟩ := chain.cover i m
  · exact ⟨c,mc,.inl rfl⟩
  exact ⟨c,mc,.inr (shell l).1.symm⟩

theorem reachable {I : Inputs} {A B : List Cell} (load : Loaded d I A B a) (chg : Changed a b) :
    Thread b (cache b) A ∧ Thread b (cache b) B ∧
    (ids (cache b) A ++ ids (cache b) B).toFinset = b.keys ∧
    (ids (cache b) A ++ ids (cache b) B).Nodup := by
  obtain ⟨la,lb,sz,_⟩ := load.info
  obtain ⟨l,r,rfl,dis,x,y⟩ := load.parts
  obtain ⟨ha,ea⟩ := links x (fun _ _ => under dis) chg
  obtain ⟨hb,eb⟩ := links y (fun _ _ q =>
    (Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some q))).trans q) chg
  have eq : (ids (cache b) A ++ ids (cache b) B).toFinset = b.keys := by
    rw [List.toFinset_append,ea,eb,chg.1,Finmap.keys_union,Finset.union_comm]
  have unique (cs : List ℕ) (e : cs.toFinset.card = cs.length) : cs.Nodup :=
    (Multiset.toFinset_card_eq_card_iff_nodup (m:=(cs : Multiset ℕ))).mp (by simpa using e)
  refine ⟨ha,hb,eq,unique _ ?_⟩
  have len (cs : List Cell) : (ids (cache b) cs).length = 2*cs.length := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      change (c.addr :: cache b c :: ids (cache b) cs).length = _
      rw [List.length_cons,List.length_cons,ih,List.length_cons];omega
  rw [eq,chg.1,sz,← la,← lb,List.length_map,List.length_map,List.length_append,len,len]
  omega

end DCH.Unified.Merger.CertRefine.Release
