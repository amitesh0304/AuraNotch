
using System;
using System.Windows;
using System.Windows.Controls;
using System.Windows.Media;

namespace AuraNotch.App.Views.Shared
{
    public partial class NavigationBar : UserControl
    {
        public event EventHandler<string>? TabSelected;

        public NavigationBar()
        {
            InitializeComponent();
        }

        private void Nav_Click(object sender, RoutedEventArgs e)
        {
            if (sender is Button button && button.Tag is string tab)
            {
                SetActiveTab(tab);
                TabSelected?.Invoke(this, tab);
            }
        }

        public void SetActiveTab(string tab)
        {
            foreach (Button button in NavigationItems.Children)
            {
                bool selected = button.Tag?.ToString() == tab;

                button.Foreground = selected
                    ? Brushes.White
                    : new SolidColorBrush(Color.FromRgb(168, 159, 152));

                button.Content = CreateIcon(button, selected);
            }
        }

        private UIElement CreateIcon(Button button, bool selected)
        {
            string glyph = button.Tag?.ToString() switch
            {
                "Media" => "\uE768",
                "Clipboard" => "\uE8C8",
                "FileShelf" => "\uE8B7",
                "Notes" => "\uE70B",
                "Timers" => "\uE121",
                "Weather" => "\uE9CA",
                "System" => "\uE9D9",
                "Notifications" => "\uE7F4",
                "Settings" => "\uE713",
                _ => "\uE10F"
            };

            var panel = new StackPanel
            {
                VerticalAlignment = VerticalAlignment.Center
            };

            panel.Children.Add(new TextBlock
            {
                Text = glyph,
                FontFamily = new FontFamily("Segoe MDL2 Assets"),
                FontSize = 19,
                HorizontalAlignment = HorizontalAlignment.Center,
                Foreground = selected ? Brushes.White :
                    new SolidColorBrush(Color.FromRgb(168, 159, 152))
            });

            panel.Children.Add(new System.Windows.Shapes.Ellipse
            {
                Width = 4,
                Height = 4,
                Fill = new SolidColorBrush(Color.FromRgb(192, 240, 110)),
                Margin = new Thickness(0, 4, 0, 0),
                Visibility = selected ? Visibility.Visible : Visibility.Collapsed
            });

            return panel;
        }
    }
}
