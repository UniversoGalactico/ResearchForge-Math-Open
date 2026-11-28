import Init
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace RF281Bank
def localMasks : List Nat := [0, 8, 12, 16, 20, 28, 76, 92, 148, 150, 156, 220, 406, 470, 476, 478, 502, 588, 589, 604, 732, 845, 973, 988, 989, 990, 1005, 1014, 1021, 1022, 1023]
def globalMasks : List Nat := [0, 4, 8, 12, 16, 20, 28, 68, 76, 84, 92, 132, 140, 148, 150, 156, 196, 204, 212, 220, 260, 324, 332, 388, 404, 406, 452, 460, 468, 470, 476, 478, 484, 500, 502, 580, 588, 589, 596, 604, 708, 716, 724, 732, 836, 844, 845, 964, 972, 973, 980, 982, 988, 989, 990, 996, 1004, 1005, 1012, 1014, 1020, 1021, 1022, 1023]
def truthMask (v0 v1 t : Int) : Nat := (if 0 ≤ ((1 : Int) * v0 + (-1 : Int) * t) then 1 else 0) + (if 0 ≤ ((1 : Int) * v1 + (-1 : Int) * t) then 2 else 0) + (if 0 ≤ ((1 : Int) * v0 + (1 : Int) * v1 + (-1 : Int) * t) then 4 else 0) + (if 0 ≤ ((2 : Int) * v0 + (-1 : Int) * t) then 8 else 0) + (if 0 ≤ ((2 : Int) * v1 + (-1 : Int) * t) then 16 else 0) + (if 0 ≤ ((1 : Int) * v0 + (1 : Int) * v1 + (-2 : Int) * t) then 32 else 0) + (if 0 ≤ ((2 : Int) * v0 + (1 : Int) * v1 + (-2 : Int) * t) then 64 else 0) + (if 0 ≤ ((1 : Int) * v0 + (2 : Int) * v1 + (-2 : Int) * t) then 128 else 0) + (if 0 ≤ ((2 : Int) * v0 + (2 : Int) * v1 + (-3 : Int) * t) then 256 else 0) + (if 0 ≤ ((3 : Int) * v0 + (1 : Int) * v1 + (-3 : Int) * t) then 512 else 0)
theorem local_complete (v0 v1 t : Int) (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1) (ht : 1 ≤ t) :
    truthMask v0 v1 t ∈ localMasks := by
  by_cases h0 : 0 ≤ ((1 : Int) * v0 + (-1 : Int) * t)
  ·
    by_cases h1 : 0 ≤ ((1 : Int) * v1 + (-1 : Int) * t)
    ·
      by_cases h2 : 0 ≤ ((1 : Int) * v0 + (1 : Int) * v1 + (-1 : Int) * t)
      ·
        by_cases h3 : 0 ≤ ((2 : Int) * v0 + (-1 : Int) * t)
        ·
          by_cases h4 : 0 ≤ ((2 : Int) * v1 + (-1 : Int) * t)
          ·
            by_cases h5 : 0 ≤ ((1 : Int) * v0 + (1 : Int) * v1 + (-2 : Int) * t)
            ·
              by_cases h6 : 0 ≤ ((2 : Int) * v0 + (1 : Int) * v1 + (-2 : Int) * t)
              ·
                by_cases h7 : 0 ≤ ((1 : Int) * v0 + (2 : Int) * v1 + (-2 : Int) * t)
                ·
                  by_cases h8 : 0 ≤ ((2 : Int) * v0 + (2 : Int) * v1 + (-3 : Int) * t)
                  ·
                    by_cases h9 : 0 ≤ ((3 : Int) * v0 + (1 : Int) * v1 + (-3 : Int) * t)
                    ·
                      simp only [truthMask, ite_eq_left h0, ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4, ite_eq_left h5, ite_eq_left h6, ite_eq_left h7, ite_eq_left h8, ite_eq_left h9] <;> decide
                    ·
                      exfalso
                      omega
                  ·
                    exfalso
                    omega
                ·
                  exfalso
                  omega
              ·
                exfalso
                omega
            ·
              exfalso
              omega
          ·
            exfalso
            omega
        ·
          exfalso
          omega
      ·
        exfalso
        omega
    ·
      by_cases h2 : 0 ≤ ((1 : Int) * v0 + (1 : Int) * v1 + (-1 : Int) * t)
      ·
        by_cases h3 : 0 ≤ ((2 : Int) * v0 + (-1 : Int) * t)
        ·
          by_cases h4 : 0 ≤ ((2 : Int) * v1 + (-1 : Int) * t)
          ·
            by_cases h5 : 0 ≤ ((1 : Int) * v0 + (1 : Int) * v1 + (-2 : Int) * t)
            ·
              by_cases h6 : 0 ≤ ((2 : Int) * v0 + (1 : Int) * v1 + (-2 : Int) * t)
              ·
                by_cases h7 : 0 ≤ ((1 : Int) * v0 + (2 : Int) * v1 + (-2 : Int) * t)
                ·
                  by_cases h8 : 0 ≤ ((2 : Int) * v0 + (2 : Int) * v1 + (-3 : Int) * t)
                  ·
                    by_cases h9 : 0 ≤ ((3 : Int) * v0 + (1 : Int) * v1 + (-3 : Int) * t)
                    ·
                      simp only [truthMask, ite_eq_left h0, ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4, ite_eq_left h5, ite_eq_left h6, ite_eq_left h7, ite_eq_left h8, ite_eq_left h9] <;> decide
                    ·
                      exfalso
                      omega
                  ·
                    exfalso
                    omega
                ·
                  exfalso
                  omega
              ·
                exfalso
                omega
            ·
              by_cases h6 : 0 ≤ ((2 : Int) * v0 + (1 : Int) * v1 + (-2 : Int) * t)
              ·
                by_cases h7 : 0 ≤ ((1 : Int) * v0 + (2 : Int) * v1 + (-2 : Int) * t)
                ·
                  by_cases h8 : 0 ≤ ((2 : Int) * v0 + (2 : Int) * v1 + (-3 : Int) * t)
                  ·
                    by_cases h9 : 0 ≤ ((3 : Int) * v0 + (1 : Int) * v1 + (-3 : Int) * t)
                    ·
                      simp only [truthMask, ite_eq_left h0, ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4, ite_eq_right h5, ite_eq_left h6, ite_eq_left h7, ite_eq_left h8, ite_eq_left h9] <;> decide
                    ·
                      exfalso
                      omega
                  ·
                    exfalso
                    omega
                ·
                  exfalso
                  omega
              ·
                exfalso
                omega
          ·
            by_cases h5 : 0 ≤ ((1 : Int) * v0 + (1 : Int) * v1 + (-2 : Int) * t)
            ·
              by_cases h6 : 0 ≤ ((2 : Int) * v0 + (1 : Int) * v1 + (-2 : Int) * t)
              ·
                by_cases h7 : 0 ≤ ((1 : Int) * v0 + (2 : Int) * v1 + (-2 : Int) * t)
                ·
                  by_cases h8 : 0 ≤ ((2 : Int) * v0 + (2 : Int) * v1 + (-3 : Int) * t)
                  ·
                    by_cases h9 : 0 ≤ ((3 : Int) * v0 + (1 : Int) * v1 + (-3 : Int) * t)
                    ·
                      simp only [truthMask, ite_eq_left h0, ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, ite_eq_right h4, ite_eq_left h5, ite_eq_left h6, ite_eq_left h7, ite_eq_left h8, ite_eq_left h9] <;> decide
                    ·
                      exfalso
                      omega
                  ·
                    exfalso
                    omega
                ·
                  exfalso
                  omega
              ·
                exfalso
                omega
            ·
              by_cases h6 : 0 ≤ ((2 : Int) * v0 + (1 : Int) * v1 + (-2 : Int) * t)
              ·
                by_cases h7 : 0 ≤ ((1 : Int) * v0 + (2 : Int) * v1 + (-2 : Int) * t)
                ·
                  by_cases h8 : 0 ≤ ((2 : Int) * v0 + (2 : Int) * v1 + (-3 : Int) * t)
                  ·
                    by_cases h9 : 0 ≤ ((3 : Int) * v0 + (1 : Int) * v1 + (-3 : Int) * t)
                    ·
                      simp only [truthMask, ite_eq_left h0, ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left h6, ite_eq_left h7, ite_eq_left h8, ite_eq_left h9] <;> decide
                    ·
                      exfalso
                      omega
                  ·
                    exfalso
                    omega
                ·
                  by_cases h8 : 0 ≤ ((2 : Int) * v0 + (2 : Int) * v1 + (-3 : Int) * t)
                  ·
                    by_cases h9 : 0 ≤ ((3 : Int) * v0 + (1 : Int) * v1 + (-3 : Int) * t)
                    ·
                      simp only [truthMask, ite_eq_left h0, ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left h6, ite_eq_right h7, ite_eq_left h8, ite_eq_left h9] <;> decide
                    ·
                      exfalso
                      omega
                  ·
                    by_cases h9 : 0 ≤ ((3 : Int) * v0 + (1 : Int) * v1 + (-3 : Int) * t)
                    ·
                      simp only [truthMask, ite_eq_left h0, ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left h6, ite_eq_right h7, ite_eq_right h8, ite_eq_left h9] <;> decide
                    ·
                      exfalso
                      omega
              ·
                exfalso
                omega
        ·
          exfalso
          omega
      ·
        exfalso
        omega
  ·
    by_cases h1 : 0 ≤ ((1 : Int) * v1 + (-1 : Int) * t)
    ·
      by_cases h2 : 0 ≤ ((1 : Int) * v0 + (1 : Int) * v1 + (-1 : Int) * t)
      ·
        by_cases h3 : 0 ≤ ((2 : Int) * v0 + (-1 : Int) * t)
        ·
          by_cases h4 : 0 ≤ ((2 : Int) * v1 + (-1 : Int) * t)
          ·
            by_cases h5 : 0 ≤ ((1 : Int) * v0 + (1 : Int) * v1 + (-2 : Int) * t)
            ·
              by_cases h6 : 0 ≤ ((2 : Int) * v0 + (1 : Int) * v1 + (-2 : Int) * t)
              ·
                by_cases h7 : 0 ≤ ((1 : Int) * v0 + (2 : Int) * v1 + (-2 : Int) * t)
                ·
                  by_cases h8 : 0 ≤ ((2 : Int) * v0 + (2 : Int) * v1 + (-3 : Int) * t)
                  ·
                    by_cases h9 : 0 ≤ ((3 : Int) * v0 + (1 : Int) * v1 + (-3 : Int) * t)
                    ·
                      simp only [truthMask, ite_eq_right h0, ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4, ite_eq_left h5, ite_eq_left h6, ite_eq_left h7, ite_eq_left h8, ite_eq_left h9] <;> decide
                    ·
                      exfalso
                      omega
                  ·
                    exfalso
                    omega
                ·
                  exfalso
                  omega
              ·
                exfalso
                omega
            ·
              by_cases h6 : 0 ≤ ((2 : Int) * v0 + (1 : Int) * v1 + (-2 : Int) * t)
              ·
                by_cases h7 : 0 ≤ ((1 : Int) * v0 + (2 : Int) * v1 + (-2 : Int) * t)
                ·
                  by_cases h8 : 0 ≤ ((2 : Int) * v0 + (2 : Int) * v1 + (-3 : Int) * t)
                  ·
                    by_cases h9 : 0 ≤ ((3 : Int) * v0 + (1 : Int) * v1 + (-3 : Int) * t)
                    ·
                      simp only [truthMask, ite_eq_right h0, ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4, ite_eq_right h5, ite_eq_left h6, ite_eq_left h7, ite_eq_left h8, ite_eq_left h9] <;> decide
                    ·
                      simp only [truthMask, ite_eq_right h0, ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4, ite_eq_right h5, ite_eq_left h6, ite_eq_left h7, ite_eq_left h8, ite_eq_right h9] <;> decide
                  ·
                    exfalso
                    omega
                ·
                  exfalso
                  omega
              ·
                exfalso
                omega
          ·
            exfalso
            omega
        ·
          by_cases h4 : 0 ≤ ((2 : Int) * v1 + (-1 : Int) * t)
          ·
            by_cases h5 : 0 ≤ ((1 : Int) * v0 + (1 : Int) * v1 + (-2 : Int) * t)
            ·
              by_cases h6 : 0 ≤ ((2 : Int) * v0 + (1 : Int) * v1 + (-2 : Int) * t)
              ·
                by_cases h7 : 0 ≤ ((1 : Int) * v0 + (2 : Int) * v1 + (-2 : Int) * t)
                ·
                  by_cases h8 : 0 ≤ ((2 : Int) * v0 + (2 : Int) * v1 + (-3 : Int) * t)
                  ·
                    by_cases h9 : 0 ≤ ((3 : Int) * v0 + (1 : Int) * v1 + (-3 : Int) * t)
                    ·
                      simp only [truthMask, ite_eq_right h0, ite_eq_left h1, ite_eq_left h2, ite_eq_right h3, ite_eq_left h4, ite_eq_left h5, ite_eq_left h6, ite_eq_left h7, ite_eq_left h8, ite_eq_left h9] <;> decide
                    ·
                      simp only [truthMask, ite_eq_right h0, ite_eq_left h1, ite_eq_left h2, ite_eq_right h3, ite_eq_left h4, ite_eq_left h5, ite_eq_left h6, ite_eq_left h7, ite_eq_left h8, ite_eq_right h9] <;> decide
                  ·
                    exfalso
                    omega
                ·
                  exfalso
                  omega
              ·
                exfalso
                omega
            ·
              by_cases h6 : 0 ≤ ((2 : Int) * v0 + (1 : Int) * v1 + (-2 : Int) * t)
              ·
                by_cases h7 : 0 ≤ ((1 : Int) * v0 + (2 : Int) * v1 + (-2 : Int) * t)
                ·
                  by_cases h8 : 0 ≤ ((2 : Int) * v0 + (2 : Int) * v1 + (-3 : Int) * t)
                  ·
                    by_cases h9 : 0 ≤ ((3 : Int) * v0 + (1 : Int) * v1 + (-3 : Int) * t)
                    ·
                      exfalso
                      omega
                    ·
                      simp only [truthMask, ite_eq_right h0, ite_eq_left h1, ite_eq_left h2, ite_eq_right h3, ite_eq_left h4, ite_eq_right h5, ite_eq_left h6, ite_eq_left h7, ite_eq_left h8, ite_eq_right h9] <;> decide
                  ·
                    exfalso
                    omega
                ·
                  exfalso
                  omega
              ·
                by_cases h7 : 0 ≤ ((1 : Int) * v0 + (2 : Int) * v1 + (-2 : Int) * t)
                ·
                  by_cases h8 : 0 ≤ ((2 : Int) * v0 + (2 : Int) * v1 + (-3 : Int) * t)
                  ·
                    by_cases h9 : 0 ≤ ((3 : Int) * v0 + (1 : Int) * v1 + (-3 : Int) * t)
                    ·
                      exfalso
                      omega
                    ·
                      simp only [truthMask, ite_eq_right h0, ite_eq_left h1, ite_eq_left h2, ite_eq_right h3, ite_eq_left h4, ite_eq_right h5, ite_eq_right h6, ite_eq_left h7, ite_eq_left h8, ite_eq_right h9] <;> decide
                  ·
                    by_cases h9 : 0 ≤ ((3 : Int) * v0 + (1 : Int) * v1 + (-3 : Int) * t)
                    ·
                      exfalso
                      omega
                    ·
                      simp only [truthMask, ite_eq_right h0, ite_eq_left h1, ite_eq_left h2, ite_eq_right h3, ite_eq_left h4, ite_eq_right h5, ite_eq_right h6, ite_eq_left h7, ite_eq_right h8, ite_eq_right h9] <;> decide
                ·
                  exfalso
                  omega
          ·
            exfalso
            omega
      ·
        exfalso
        omega
    ·
      by_cases h2 : 0 ≤ ((1 : Int) * v0 + (1 : Int) * v1 + (-1 : Int) * t)
      ·
        by_cases h3 : 0 ≤ ((2 : Int) * v0 + (-1 : Int) * t)
        ·
          by_cases h4 : 0 ≤ ((2 : Int) * v1 + (-1 : Int) * t)
          ·
            by_cases h5 : 0 ≤ ((1 : Int) * v0 + (1 : Int) * v1 + (-2 : Int) * t)
            ·
              exfalso
              omega
            ·
              by_cases h6 : 0 ≤ ((2 : Int) * v0 + (1 : Int) * v1 + (-2 : Int) * t)
              ·
                by_cases h7 : 0 ≤ ((1 : Int) * v0 + (2 : Int) * v1 + (-2 : Int) * t)
                ·
                  by_cases h8 : 0 ≤ ((2 : Int) * v0 + (2 : Int) * v1 + (-3 : Int) * t)
                  ·
                    by_cases h9 : 0 ≤ ((3 : Int) * v0 + (1 : Int) * v1 + (-3 : Int) * t)
                    ·
                      simp only [truthMask, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4, ite_eq_right h5, ite_eq_left h6, ite_eq_left h7, ite_eq_left h8, ite_eq_left h9] <;> decide
                    ·
                      simp only [truthMask, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4, ite_eq_right h5, ite_eq_left h6, ite_eq_left h7, ite_eq_left h8, ite_eq_right h9] <;> decide
                  ·
                    by_cases h9 : 0 ≤ ((3 : Int) * v0 + (1 : Int) * v1 + (-3 : Int) * t)
                    ·
                      simp only [truthMask, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4, ite_eq_right h5, ite_eq_left h6, ite_eq_left h7, ite_eq_right h8, ite_eq_left h9] <;> decide
                    ·
                      simp only [truthMask, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4, ite_eq_right h5, ite_eq_left h6, ite_eq_left h7, ite_eq_right h8, ite_eq_right h9] <;> decide
                ·
                  by_cases h8 : 0 ≤ ((2 : Int) * v0 + (2 : Int) * v1 + (-3 : Int) * t)
                  ·
                    exfalso
                    omega
                  ·
                    by_cases h9 : 0 ≤ ((3 : Int) * v0 + (1 : Int) * v1 + (-3 : Int) * t)
                    ·
                      simp only [truthMask, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4, ite_eq_right h5, ite_eq_left h6, ite_eq_right h7, ite_eq_right h8, ite_eq_left h9] <;> decide
                    ·
                      simp only [truthMask, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4, ite_eq_right h5, ite_eq_left h6, ite_eq_right h7, ite_eq_right h8, ite_eq_right h9] <;> decide
              ·
                by_cases h7 : 0 ≤ ((1 : Int) * v0 + (2 : Int) * v1 + (-2 : Int) * t)
                ·
                  by_cases h8 : 0 ≤ ((2 : Int) * v0 + (2 : Int) * v1 + (-3 : Int) * t)
                  ·
                    exfalso
                    omega
                  ·
                    by_cases h9 : 0 ≤ ((3 : Int) * v0 + (1 : Int) * v1 + (-3 : Int) * t)
                    ·
                      exfalso
                      omega
                    ·
                      simp only [truthMask, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4, ite_eq_right h5, ite_eq_right h6, ite_eq_left h7, ite_eq_right h8, ite_eq_right h9] <;> decide
                ·
                  by_cases h8 : 0 ≤ ((2 : Int) * v0 + (2 : Int) * v1 + (-3 : Int) * t)
                  ·
                    exfalso
                    omega
                  ·
                    by_cases h9 : 0 ≤ ((3 : Int) * v0 + (1 : Int) * v1 + (-3 : Int) * t)
                    ·
                      exfalso
                      omega
                    ·
                      simp only [truthMask, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7, ite_eq_right h8, ite_eq_right h9] <;> decide
          ·
            by_cases h5 : 0 ≤ ((1 : Int) * v0 + (1 : Int) * v1 + (-2 : Int) * t)
            ·
              exfalso
              omega
            ·
              by_cases h6 : 0 ≤ ((2 : Int) * v0 + (1 : Int) * v1 + (-2 : Int) * t)
              ·
                by_cases h7 : 0 ≤ ((1 : Int) * v0 + (2 : Int) * v1 + (-2 : Int) * t)
                ·
                  exfalso
                  omega
                ·
                  by_cases h8 : 0 ≤ ((2 : Int) * v0 + (2 : Int) * v1 + (-3 : Int) * t)
                  ·
                    exfalso
                    omega
                  ·
                    by_cases h9 : 0 ≤ ((3 : Int) * v0 + (1 : Int) * v1 + (-3 : Int) * t)
                    ·
                      simp only [truthMask, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left h6, ite_eq_right h7, ite_eq_right h8, ite_eq_left h9] <;> decide
                    ·
                      simp only [truthMask, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left h6, ite_eq_right h7, ite_eq_right h8, ite_eq_right h9] <;> decide
              ·
                by_cases h7 : 0 ≤ ((1 : Int) * v0 + (2 : Int) * v1 + (-2 : Int) * t)
                ·
                  exfalso
                  omega
                ·
                  by_cases h8 : 0 ≤ ((2 : Int) * v0 + (2 : Int) * v1 + (-3 : Int) * t)
                  ·
                    exfalso
                    omega
                  ·
                    by_cases h9 : 0 ≤ ((3 : Int) * v0 + (1 : Int) * v1 + (-3 : Int) * t)
                    ·
                      exfalso
                      omega
                    ·
                      simp only [truthMask, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7, ite_eq_right h8, ite_eq_right h9] <;> decide
        ·
          by_cases h4 : 0 ≤ ((2 : Int) * v1 + (-1 : Int) * t)
          ·
            by_cases h5 : 0 ≤ ((1 : Int) * v0 + (1 : Int) * v1 + (-2 : Int) * t)
            ·
              exfalso
              omega
            ·
              by_cases h6 : 0 ≤ ((2 : Int) * v0 + (1 : Int) * v1 + (-2 : Int) * t)
              ·
                exfalso
                omega
              ·
                by_cases h7 : 0 ≤ ((1 : Int) * v0 + (2 : Int) * v1 + (-2 : Int) * t)
                ·
                  by_cases h8 : 0 ≤ ((2 : Int) * v0 + (2 : Int) * v1 + (-3 : Int) * t)
                  ·
                    exfalso
                    omega
                  ·
                    by_cases h9 : 0 ≤ ((3 : Int) * v0 + (1 : Int) * v1 + (-3 : Int) * t)
                    ·
                      exfalso
                      omega
                    ·
                      simp only [truthMask, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, ite_eq_left h4, ite_eq_right h5, ite_eq_right h6, ite_eq_left h7, ite_eq_right h8, ite_eq_right h9] <;> decide
                ·
                  by_cases h8 : 0 ≤ ((2 : Int) * v0 + (2 : Int) * v1 + (-3 : Int) * t)
                  ·
                    exfalso
                    omega
                  ·
                    by_cases h9 : 0 ≤ ((3 : Int) * v0 + (1 : Int) * v1 + (-3 : Int) * t)
                    ·
                      exfalso
                      omega
                    ·
                      simp only [truthMask, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, ite_eq_left h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7, ite_eq_right h8, ite_eq_right h9] <;> decide
          ·
            exfalso
            omega
      ·
        by_cases h3 : 0 ≤ ((2 : Int) * v0 + (-1 : Int) * t)
        ·
          by_cases h4 : 0 ≤ ((2 : Int) * v1 + (-1 : Int) * t)
          ·
            exfalso
            omega
          ·
            by_cases h5 : 0 ≤ ((1 : Int) * v0 + (1 : Int) * v1 + (-2 : Int) * t)
            ·
              exfalso
              omega
            ·
              by_cases h6 : 0 ≤ ((2 : Int) * v0 + (1 : Int) * v1 + (-2 : Int) * t)
              ·
                exfalso
                omega
              ·
                by_cases h7 : 0 ≤ ((1 : Int) * v0 + (2 : Int) * v1 + (-2 : Int) * t)
                ·
                  exfalso
                  omega
                ·
                  by_cases h8 : 0 ≤ ((2 : Int) * v0 + (2 : Int) * v1 + (-3 : Int) * t)
                  ·
                    exfalso
                    omega
                  ·
                    by_cases h9 : 0 ≤ ((3 : Int) * v0 + (1 : Int) * v1 + (-3 : Int) * t)
                    ·
                      exfalso
                      omega
                    ·
                      simp only [truthMask, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7, ite_eq_right h8, ite_eq_right h9] <;> decide
        ·
          by_cases h4 : 0 ≤ ((2 : Int) * v1 + (-1 : Int) * t)
          ·
            by_cases h5 : 0 ≤ ((1 : Int) * v0 + (1 : Int) * v1 + (-2 : Int) * t)
            ·
              exfalso
              omega
            ·
              by_cases h6 : 0 ≤ ((2 : Int) * v0 + (1 : Int) * v1 + (-2 : Int) * t)
              ·
                exfalso
                omega
              ·
                by_cases h7 : 0 ≤ ((1 : Int) * v0 + (2 : Int) * v1 + (-2 : Int) * t)
                ·
                  exfalso
                  omega
                ·
                  by_cases h8 : 0 ≤ ((2 : Int) * v0 + (2 : Int) * v1 + (-3 : Int) * t)
                  ·
                    exfalso
                    omega
                  ·
                    by_cases h9 : 0 ≤ ((3 : Int) * v0 + (1 : Int) * v1 + (-3 : Int) * t)
                    ·
                      exfalso
                      omega
                    ·
                      simp only [truthMask, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7, ite_eq_right h8, ite_eq_right h9] <;> decide
          ·
            by_cases h5 : 0 ≤ ((1 : Int) * v0 + (1 : Int) * v1 + (-2 : Int) * t)
            ·
              exfalso
              omega
            ·
              by_cases h6 : 0 ≤ ((2 : Int) * v0 + (1 : Int) * v1 + (-2 : Int) * t)
              ·
                exfalso
                omega
              ·
                by_cases h7 : 0 ≤ ((1 : Int) * v0 + (2 : Int) * v1 + (-2 : Int) * t)
                ·
                  exfalso
                  omega
                ·
                  by_cases h8 : 0 ≤ ((2 : Int) * v0 + (2 : Int) * v1 + (-3 : Int) * t)
                  ·
                    exfalso
                    omega
                  ·
                    by_cases h9 : 0 ≤ ((3 : Int) * v0 + (1 : Int) * v1 + (-3 : Int) * t)
                    ·
                      exfalso
                      omega
                    ·
                      simp only [truthMask, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7, ite_eq_right h8, ite_eq_right h9] <;> decide

theorem local_in_global (x : Nat) (hx : x ∈ localMasks) : x ∈ globalMasks := by
  have hc : localMasks.all (fun a => globalMasks.contains a) = true := by decide
  exact List.contains_iff_mem.mp (List.all_eq_true.mp hc x hx)

theorem global_closed (x y : Nat) (hx : x ∈ globalMasks) (hy : y ∈ globalMasks) : (x &&& y) ∈ globalMasks := by
  have hc : globalMasks.all (fun a => globalMasks.all (fun b => globalMasks.contains (a &&& b))) = true := by decide
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp hc x hx) y hy)

theorem product_masks_complete (start : Nat) (hs : start ∈ localMasks) (tail : List Nat)
    (ht : ∀ x, x ∈ tail → x ∈ localMasks) : tail.foldl Nat.land start ∈ globalMasks := by
  have hg : start ∈ globalMasks := local_in_global start hs
  clear hs
  induction tail generalizing start with
  | nil => exact hg
  | cons x xs ih =>
    apply ih (start &&& x)
    · exact (fun y hy => ht y (by simp [hy]))
    · exact global_closed start x hg (local_in_global x (ht x (by simp)))
theorem witness_0 : truthMask (0 : Int) (0 : Int) (1 : Int) = 0 := by decide
theorem witness_8 : truthMask (1 : Int) (0 : Int) (2 : Int) = 8 := by decide
theorem witness_12 : truthMask (2 : Int) (1 : Int) (3 : Int) = 12 := by decide
theorem witness_16 : truthMask (0 : Int) (1 : Int) (2 : Int) = 16 := by decide
theorem witness_20 : truthMask (1 : Int) (2 : Int) (3 : Int) = 20 := by decide
theorem witness_28 : truthMask (1 : Int) (1 : Int) (2 : Int) = 28 := by decide
theorem witness_76 : truthMask (4 : Int) (2 : Int) (5 : Int) = 76 := by decide
theorem witness_92 : truthMask (3 : Int) (2 : Int) (4 : Int) = 92 := by decide
theorem witness_148 : truthMask (2 : Int) (4 : Int) (5 : Int) = 148 := by decide
theorem witness_150 : truthMask (0 : Int) (1 : Int) (1 : Int) = 150 := by decide
theorem witness_156 : truthMask (2 : Int) (3 : Int) (4 : Int) = 156 := by decide
theorem witness_220 : truthMask (2 : Int) (2 : Int) (3 : Int) = 220 := by decide
theorem witness_406 : truthMask (0 : Int) (3 : Int) (2 : Int) = 406 := by decide
theorem witness_470 : truthMask (1 : Int) (4 : Int) (3 : Int) = 470 := by decide
theorem witness_476 : truthMask (4 : Int) (5 : Int) (6 : Int) = 476 := by decide
theorem witness_478 : truthMask (1 : Int) (2 : Int) (2 : Int) = 478 := by decide
theorem witness_502 : truthMask (0 : Int) (2 : Int) (1 : Int) = 502 := by decide
theorem witness_588 : truthMask (6 : Int) (3 : Int) (7 : Int) = 588 := by decide
theorem witness_589 : truthMask (1 : Int) (0 : Int) (1 : Int) = 589 := by decide
theorem witness_604 : truthMask (5 : Int) (3 : Int) (6 : Int) = 604 := by decide
theorem witness_732 : truthMask (4 : Int) (3 : Int) (5 : Int) = 732 := by decide
theorem witness_845 : truthMask (3 : Int) (0 : Int) (2 : Int) = 845 := by decide
theorem witness_973 : truthMask (4 : Int) (1 : Int) (3 : Int) = 973 := by decide
theorem witness_988 : truthMask (3 : Int) (3 : Int) (4 : Int) = 988 := by decide
theorem witness_989 : truthMask (2 : Int) (1 : Int) (2 : Int) = 989 := by decide
theorem witness_990 : truthMask (2 : Int) (3 : Int) (3 : Int) = 990 := by decide
theorem witness_1005 : truthMask (2 : Int) (0 : Int) (1 : Int) = 1005 := by decide
theorem witness_1014 : truthMask (0 : Int) (3 : Int) (1 : Int) = 1014 := by decide
theorem witness_1021 : truthMask (3 : Int) (1 : Int) (2 : Int) = 1021 := by decide
theorem witness_1022 : truthMask (1 : Int) (3 : Int) (2 : Int) = 1022 := by decide
theorem witness_1023 : truthMask (1 : Int) (1 : Int) (1 : Int) = 1023 := by decide
#print axioms local_complete
#print axioms local_in_global
#print axioms global_closed
#print axioms product_masks_complete
#print axioms witness_0
#print axioms witness_8
#print axioms witness_12
#print axioms witness_16
#print axioms witness_20
#print axioms witness_28
#print axioms witness_76
#print axioms witness_92
#print axioms witness_148
#print axioms witness_150
#print axioms witness_156
#print axioms witness_220
#print axioms witness_406
#print axioms witness_470
#print axioms witness_476
#print axioms witness_478
#print axioms witness_502
#print axioms witness_588
#print axioms witness_589
#print axioms witness_604
#print axioms witness_732
#print axioms witness_845
#print axioms witness_973
#print axioms witness_988
#print axioms witness_989
#print axioms witness_990
#print axioms witness_1005
#print axioms witness_1014
#print axioms witness_1021
#print axioms witness_1022
#print axioms witness_1023
end RF281Bank
