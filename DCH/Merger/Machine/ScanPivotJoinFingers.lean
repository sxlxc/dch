module

public import DCH.Merger.Machine.ScanPivotJoinResult
import Mathlib.Tactic

/-! The two retained outer endpoints and block-end fingers are precisely the four values consumed by the joined splitter. At a successful cut the same returned cell becomes the terminal pointer of both children. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


open CandidateWindow

variable {S T : Finset Point} {G : Finset Shortcut}
  {p q : SiteEnd S T G} {st : PayloadState S} {sl : Slice (SiteInput S)} {a b : ℕ}
  {heap : Storage} {loc : Point → ℕ} {xs : List ℕ} {f : PayloadQuery st p q}

/-- Cached endpoints of the full chain, left component and right component. -/
structure Header where
  first : Option ℕ
  last : Option ℕ
  left : Option ℕ
  right : Option ℕ

def Header.input (h : Header) : ProbeTree.Junction.Input Ptr :=
  ⟨.start,pointer .start h.last,pointer .start h.left,pointer .high h.right⟩

def Header.Matches (h : Header) (xs : List ℕ) (a b : ℕ) :=
  h.first=xs.head? ∧ h.last=xs.getLast? ∧
    h.left=(xs.take a).getLast? ∧ h.right=(xs.drop b).head?

theorem row_take {i : ℕ} (lt : i≤xs.length) :
    pointer .start (xs.take i).getLast?=row xs i := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [List.getLast?_eq_getElem?,List.length_take,min_eq_left lt,Nat.add_sub_cancel,
      List.getElem?_take_of_lt (Nat.lt_succ_self i),List.getElem?_eq_getElem (show i<xs.length from lt),
      row_real (show i<xs.length from lt)]
    rfl

theorem Header.correct {h : Header} (m : h.Matches xs a b) (le : a≤xs.length) :
    h.input=front (row xs) xs.length a b ∧ tape heap h.first h.last=source heap xs := by
  obtain ⟨x,y,z,w⟩ := m
  have last := row_take (xs:=xs) (le_refl xs.length)
  rw [List.take_length] at last
  rw [Header.input,x,y,z,w,last,row_take le,List.head?_eq_getElem?,List.getElem?_drop,Nat.add_zero]
  exact ⟨rfl,rfl⟩

theorem Segment.parts (s : Segment heap xs) (i : ℕ) :
    Segment heap (xs.take i) ∧ Segment heap (xs.drop i) := by
  obtain ⟨u,f⟩ := s.forward
  obtain ⟨v,b⟩ := s.back
  have l : []++xs.take i++xs.drop i=xs := by simp
  have r : xs.take i++xs.drop i++[]=xs := by simp
  exact ⟨middle (a:=u) (b:=v) (xs:=[]) (zs:=xs.drop i)
      (by rw [l];exact f) (by rw [l];exact b) (by rw [l];exact s.unique),
    middle (a:=u) (b:=v) (xs:=xs.take i) (zs:=[])
      (by rw [r];exact f) (by rw [r];exact b) (by rw [r];exact s.unique)⟩

theorem Window.children (win : Window heap loc st.rows xs) (z : PayloadPivot f) :
    Window heap loc z.left (xs.take (z.rank+1)) ∧ Window heap loc z.right (xs.drop z.rank) := by
  exact ⟨⟨(win.segment.parts _).1,
      by rw [List.map_take,win.labels,PayloadPivot.left,Slice.left_items,List.map_take],
      by rw [List.map_take,win.names,PayloadPivot.left,Slice.left_items,List.map_take]⟩,
    ⟨(win.segment.parts _).2,
      by rw [List.map_drop,win.labels,PayloadPivot.right,Slice.right_items,Nat.add_sub_cancel,List.map_drop],
      by rw [List.map_drop,win.names,PayloadPivot.right,Slice.right_items,Nat.add_sub_cancel,List.map_drop]⟩⟩

theorem endpoints {i : ℕ} (lt : i<xs.length) :
    (xs.take (i+1)).head?=xs.head? ∧ (xs.take (i+1)).getLast?=some xs[i] ∧
    (xs.drop i).head?=some xs[i] ∧ (xs.drop i).getLast?=xs.getLast? := by
  simp only [List.head?_eq_getElem?,List.getLast?_eq_getElem?,List.length_take,min_eq_left (show i+1≤xs.length from lt),
    Nat.add_sub_cancel,List.getElem?_take_of_lt (Nat.lt_succ_self i),
    List.getElem?_take_of_lt (Nat.zero_lt_succ i),List.getElem?_drop,List.length_drop,
    Nat.add_zero,List.getElem?_eq_getElem lt,show i+(xs.length-i-1)=xs.length-1 by omega]
  exact ⟨trivial,trivial,trivial,trivial⟩

end DCH.Merger.Physical.PaperReplace.Direct.Junction
